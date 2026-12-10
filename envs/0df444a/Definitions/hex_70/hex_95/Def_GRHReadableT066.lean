-- Prove2me | Definitions.hex_70.hex_95.Def_GRHReadableT066
-- name    : GRHReadableT066
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:23:56.181299+00:00
-- url     : https://prove2.me/theorems/709549ff-dd15-5b0f-af0b-aafd7a54a693
-- title:
--   Definitions bundle GRHReadableT066 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 103 declarations of that development: 9 definitions, 5 inductive types or structures, 3 instances, 85 theorems and 1 other declaration. The definitions and types are `GRHReadable.New.GL.blockScalar`, `GRHReadable.New.IsTameGeneratorFor`, `GRHReadable.New.Lift.GalLattice`, `GRHReadable.New.Lift.InClass`, `GRHReadable.New.Period.extensionRep`, `GRHReadable.New.Period.pPowMultiples`, `GRHReadable.New.RealPlace.IsUnimodularHaar`, `GRHReadable.New.RelationSetting`, `GRHReadable.New.RelationSetting.IsRelation`, `GRHReadable.New.RelationSetting.cocycles`, `GRHReadable.New.RelationSetting.relations`, `GRHReadable.New.SplitPrime`, `GRHReadable.New.minorsMatrix`, `GRHReadable.New.selmerZ1`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.SemilocalProducts`, `Lib.Adelic.Reduction.DefiniteClassSums`, `Lib.Adelic.Reduction.FiniteVolume`, `Lib.ClassField.GreenbergWiles.Relations`, `Lib.ClassField.GreenbergWiles.SelmerLevels`, `Lib.ClassField.HeckeCharacter.AlgebraicValues`, `Lib.ClassField.LocalDuality.CrystallineDuality`, `Lib.DiscreteSeries.Bessel.Basic`, `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure`, `Lib.DiscreteSeries.Bruhat.FloorMeasures`, `Lib.DiscreteSeries.Bruhat.SphereFibres`, `Lib.GLn.SchurModule.TensorModel`, `Lib.GLn.SchurModule.WeylKernel`, `Lib.General.LinearAlgebra.MatricesNearIdentity`, `Lib.General.LinearAlgebra.MinorProducts`, `Lib.PadicHodge.BlochKato`, `Lib.Weil.Construction.AdelicRepresentation`, `Lib.Weil.Construction.VacuumProjections`, `Lib.Weil.MixedModel.NamedData`, `Lib.Weil.Unramified.HeckeGL`, `Lib.Weil.Unramified.SplitHecke`, `New.Appendix.DiscreteSeries.MinorSecondOrder`, `New.Appendix.DiscreteSeries.Positions`, `New.Appendix.DiscreteSeries.StationaryPosition`, `New.Congruences.LocalLoss.CrystallineCocycles`, `New.Reduction.Lattices.Colength`, `New.Spanning.Bessel.Basic`.
--
--   **Imports.** It imports the bundles `GRHReadableT044`, `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT047`, `GRHReadableT048`, `GRHReadableT049`, `GRHReadableT050`, `GRHReadableT051` and `GRHReadableT052` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT080`, `GRHReadableT081`, `GRHReadableT083`, `GRHReadableT087`, `GRHReadableT089` and `GRHReadableT090`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_f3.hex_db.Def_GRHReadableT044
import Definitions.hex_86.hex_4e.Def_GRHReadableT045
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046
import Definitions.hex_94.hex_34.Def_GRHReadableT047
import Definitions.hex_28.hex_83.Def_GRHReadableT048
import Definitions.hex_e7.hex_88.Def_GRHReadableT049
import Definitions.hex_8d.hex_a4.Def_GRHReadableT050
import Definitions.hex_c4.hex_46.Def_GRHReadableT051
import Definitions.hex_02.hex_cb.Def_GRHReadableT052

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MinorProducts
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of principal minors, Fischer's inequality and the Cauchy–Binet formula

For an integer vector `w` and an invertible complex matrix `x`, m_w(x) = `New.weightMinors w x` is
the product over all integers `t` of the principal minors `New.principalMinor` of `x` on
`{i | t ≤ w i}`. The factors with `t ≤ 0` are divided by `x.det`. The file develops the calculus of
m_w and the closure properties of the invertible triangular matrices `New.IsBorelMatrix o`.

## Main definitions and results

* `New.weightMinors_eq_det_zpow_mul_prod`: the finite form `x.det ^ a * ∏_{a < t ≤ b}` of minors,
  when `a ≤ w ≤ b`.
* `New.fischer_det_inequality`: for a positive semidefinite matrix in 2×2 block form,
  |det z| ≤ |det z₁₁| · |det z₂₂|.
* `New.fischer_inequality`: for positive semidefinite z, the principal minor
  (`New.principalMinor`) on a disjoint union of two index sets is at most, in absolute value, the
  product of the two principal minors.
* `New.hadamard_det_inequality`: for positive semidefinite z, |det z| is at most the product of
  the |z_ii|.
* `New.det_mul_eq_sum_minors`: the Cauchy–Binet formula.
* `New.det_fromCols_eq_sum_minors`, `New.sum_norm_det_fromCols_sq_le`: the Laplace expansion along
  a block of columns and a bound for its complementary minors.
-/

/-!
## The products m_w of principal minors and invertible triangular matrices

The matrices with `New.IsBorelMatrix o` (invertible, `b i j = 0` when `o j < o i`) are closed under
products and inverses. For injective `o` their diagonal entries are non-zero and multiply.
-/

/-! ## Fischer's inequality for principal minors of positive semidefinite matrices -/

section FischerInequality

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.Fin _root_.Matrix.Fin

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Hadamard's inequality: for a positive semidefinite complex matrix z, |det z| is at most the
product of the |z_ii|.

A weaker form of Hadamard's inequality as in Horn and Johnson, omitting the equality case. -/
lemma New.hadamard_det_inequality {k : ℕ} {z : Matrix (Fin k) (Fin k) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ∏ i : Fin k, ‖z i i‖ := by
  induction k with
  | zero => simp [prod_univ_zero]
  | succ k ih =>
    -- split off the last row and column by Fischer's inequality
    let z' : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℂ := z.submatrix finSumFinEquiv finSumFinEquiv
    have h_last : z'.toBlocks₂₂.det = z (last k) (last k) := det_unique _
    calc ‖z.det‖ = ‖z'.det‖ := by rw [det_submatrix_equiv_self]
      _ ≤ ‖z'.toBlocks₁₁.det‖ * ‖z'.toBlocks₂₂.det‖ := fischer_det_inequality (hz.submatrix _)
      _ ≤ (∏ i : Fin k, ‖z i.castSucc i.castSucc‖) * ‖z (last k) (last k)‖ := by
        rw [h_last]
        gcongr
        exact ih (hz.submatrix castSucc)
      _ = ∏ i : Fin (k + 1), ‖z i i‖ := (prod_univ_castSucc fun i ↦ ‖z i i‖).symm

end FischerInequality

/-!
## Expansions in minors

The Cauchy–Binet formula and the Laplace expansion of a determinant along a block of columns, both
read off from the standard basis of an exterior power, and a bound for the complementary minors of
the Laplace expansion by the Cauchy–Binet formula and Hadamard's inequality.
-/

section MinorExpansions

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Set.powersetCard _root_.ComplexOrder

namespace New

variable {R I L N c : Type} [CommRing R] {k : ℕ}

/-- The Laplace expansion along the first `k` columns, when these are combinations, with
coefficients `X`, of the unit columns at the rows `r`. Here `e` identifies the index set `L` with
these `k` columns followed by those of `Z`, and `enumSubset S` lists a `k`-set `S` in increasing
order. The determinant is the sum over `S` of the minor of `X` on `S` times the determinant with
the unit columns at `r ∘ enumSubset S` in place of the first `k` columns. -/
theorem det_fromCols_eq_sum_minors [Fintype L] [DecidableEq L] [Fintype N] [LinearOrder N]
    (e : L ≃ Fin k ⊕ c) (r : N → L) (X : Matrix N (Fin k) R) (Z : Matrix L c R) :
    ((fromCols ((1 : Matrix L L R).submatrix id r * X) Z).submatrix id e).det =
      ∑ S : Set.powersetCard N k, (X.submatrix (enumSubset S) id).det *
        ((fromCols ((1 : Matrix L L R).submatrix id (r ∘ enumSubset S)) Z).submatrix id e).det := by
  -- The determinant is an alternating form `f` in its first `k` columns. Expand in minors the
  -- form `F`, which is `f` evaluated at combinations of the unit columns `M`.
  obtain ⟨f, hf⟩ := exists_alternatingMap_det_fromCols e Z
  let M : Matrix L N R := (1 : Matrix L L R).submatrix id r
  let F : (N → R) [⋀^Fin k]→ₗ[R] R := f.compLinearMap M.mulVecLin
  have h_right (S : Set.powersetCard N k) : F (fun a ↦ Pi.single (enumSubset S a) 1) =
      f fun a ↦ ((1 : Matrix L L R).submatrix id (r ∘ enumSubset S)).col a :=
    congrArg f (funext fun a ↦ mulVec_single_one M (enumSubset S a))
  simp_rw [hf, ← h_right]
  exact alternatingMap_eq_sum_minors F X

/-- The complementary minors in the Laplace expansion have squared moduli with sum at most the
product of the squared lengths of the columns of `Z`. Here `e` identifies the index set `L` with
`k` columns followed by those of `Z`, and the `k` unit columns are at the rows `r ∘ enumSubset S`,
the images under the embedding `r` of the `k`-set `S` in increasing order. -/
theorem sum_norm_det_fromCols_sq_le [Fintype L] [DecidableEq L] [Fintype c] [Fintype N]
    [LinearOrder N] (e : L ≃ Fin k ⊕ c) (r : N ↪ L) (Z : Matrix L c ℂ) :
    ∑ S : Set.powersetCard N k,
        ‖((fromCols ((1 : Matrix L L ℂ).submatrix id (r ∘ enumSubset S)) Z).submatrix
          id e).det‖ ^ 2 ≤
      ∏ b : c, ∑ x : L, ‖Z x b‖ ^ 2 := by
  classical
  let _ : LinearOrder L := .lift' (Fintype.equivFin L) (Equiv.injective _)
  let ε : c ≃ Fin (Fintype.card c) := Fintype.equivFin c
  let Z' := Z.submatrix id ε.symm
  have h_card : Fintype.card c + k = Fintype.card L := by simp [Fintype.card_congr e, add_comm]
  -- `T S` is the set of rows outside `r S`.
  let T (S : Set.powersetCard N k) := compl h_card (Set.powersetCard.map k r S)
  have T_inj : Function.Injective T := fun S S' h ↦ by simpa [T, Subtype.ext_iff] using h
  -- The rows `r S` and `T S` together enumerate all rows.
  have h_bij (S : Set.powersetCard N k) :
      Function.Bijective (Sum.elim (r ∘ enumSubset S) (enumSubset (T S) ∘ ε)) := by
    rw [Fintype.bijective_iff_surjective_and_card, Fintype.card_congr e]
    refine ⟨fun x ↦ ?_, rfl⟩
    by_cases hx : x ∈ Set.powersetCard.map k r S
    · obtain ⟨y, hy, rfl⟩ := (mem_map_iff_mem_range k r S x).1 hx
      obtain ⟨a, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem S y).2 hy
      exact ⟨.inl a, rfl⟩
    · obtain ⟨b, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem (T S) x).2 (by simpa [T] using hx)
      exact ⟨.inr (ε.symm b), by simp⟩
  calc
    _ = ∑ S, ‖(Z'.submatrix (enumSubset (T S)) id).det‖ ^ 2 := by
      refine sum_congr rfl fun S _ ↦ ?_
      rw [norm_det_fromCols_one_submatrix e (h_bij S) Z, ← det_submatrix_equiv_self ε]
      simp [Z']
    _ ≤ ∑ U, ‖(Z'.submatrix (enumSubset U) id).det‖ ^ 2 := by
      rw [← sum_image (f := fun U ↦ ‖(Z'.submatrix (enumSubset U) id).det‖ ^ 2) T_inj.injOn]
      exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    -- Cauchy–Binet
    _ = ‖(Z'ᴴ * Z').det‖ := by
      simp [det_mul_eq_sum_minors, ← conjTranspose_submatrix, Complex.mul_conj',
        ← Complex.ofReal_pow, ← Complex.ofReal_sum, abs_sum_of_nonneg]
    -- Hadamard's inequality
    _ ≤ ∏ b, ‖(Z'ᴴ * Z') b b‖ := hadamard_det_inequality (posSemidef_conjTranspose_mul_self Z')
    _ = ∏ b : c, ∑ x : L, ‖Z x b‖ ^ 2 := by
      refine (Fintype.prod_equiv ε _ _ fun b ↦ ?_).symm
      simp [Z', mul_apply, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        abs_of_nonneg (sum_nonneg fun x _ ↦ sq_nonneg ‖Z x b‖)]

end New

end MinorExpansions
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FiniteVolume
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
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

/-!
## Mahler's criterion for frames of varying forms

Let an adelic frame `y` of a rational form `J` have its Gram matrix in a compact set. Take the
basis dual to a reduced basis at `y` (`New.Core.exists_isCompact_profileBases`), with some of its
columns set to zero. This matrix is bounded at `y` and has one of finitely many Gram matrices
(`New.exists_isBoundedDualBasis`).
-/

section MahlerForms

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New _root_.Core _root_.GRHReadable.New.Core _root_.Units _root_.GRHReadable.Set _root_.Set

namespace New

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]

/-- For `m = y⁻¹ Y (dyadicDiag x)⁻¹`, the product of `mᴴ` with the Gram matrix `yᴴ J y` is
`(dyadicDiag x)⁻¹ᴴ W⁻¹ y`, where `W = formDual J Y` is the basis dual to `Y` for the form `J`.
Here `dyadicDiag x` is diagonal with entries `2 ^ x i` at the infinite places and `1` at the
others. -/
lemma star_frame_mul_gram_eq_star_dyadicDiag_inv_mul (J Y : GL n E) (y : GL n (𝔸 E)) (x : n → ℤ) :
    star (y⁻¹ * Y.map toAdele * (dyadicDiag x)⁻¹) * (star y * J.map toAdele * y) =
      star (dyadicDiag x : GL n (𝔸 E))⁻¹ * ((formDual J Y)⁻¹.map toAdele * y) := by
  ext1
  simp [formDual, mul_assoc, star_eq_conjTranspose, conjTranspose_nonsing_inv]

/-- The conjugate transpose of `(dyadicDiag x)⁻¹` times the projection off `s` is diagonal, with
entry `0` at the indices in `s` and, at the other indices `j`, the idele that is `2 ^ (-x j)` at
the infinite places and `1` at the finite ones. -/
lemma star_dyadicDiag_inv_mul_projectionOff (x : n → ℤ) (s : Finset n) :
    (star (dyadicDiag x : GL n (𝔸 E))⁻¹).val * (projectionOff E s).map toAdele =
      diagonal fun j : n ↦ if j ∈ s then 0 else (twoAtInfinity E ^ (-x j)).val := by
  -- The diagonal entries are real, hence `star` fixes the first factor.
  have h_star : (star (dyadicDiag x : GL n (𝔸 E))⁻¹).val =
      diagonal fun j ↦ (twoAtInfinity E ^ (-x j)).val := by
    simp [dyadicDiag, twoAtInfinity, star_eq_conjTranspose, ← map_zpow, ← map_inv, funext_iff,
      Prod.ext_iff]
  rw [h_star, projectionOff, diagonal_map (map_zero _), diagonal_mul_diagonal]
  simp [apply_ite toAdele]

end New

end MahlerForms

/-!
## Haar measure on the adelic unitary group and integration over [G]

The `volume` on the adelic unitary group `New.G` is a Haar measure: `G` is a product whose first
factor `GInf` carries a product (pi) Haar measure, and `volume` on `G` is the product measure.
-/

/-! ## Finite volume of [G] and integrability of counts of rational matrices -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.DefiniteClassSums
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.HasFiniteType end GRHReadable.New.HasFiniteType
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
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

/-!
## Unimodularity and the integral over [G] as a class sum

The Haar measures of `New.Gf` (finite points) and `New.G` (all adelic points) are right invariant.
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Set _root_.Set _root_.DoubleCoset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.New.HasFiniteType

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {W : Type*} [RCLike W]

namespace Space

/-- Unfolding on a space with all signs `1`: for `Φ` integrable on `G`, the sum
`g ↦ ∑ γ ∈ Γ, Φ (γ g)` over the rational points `Γ = V.Γ`, written as an integral for the counting
measure, is integrable on `[G]`, with the same integral as `Φ`. Integration on `[G] = Γ \ G` is by
`V.quotMeasure`. -/
lemma integral_quotMeasure_integral {V : Space E n 1} {Φ : G E (1 : n → ℤˣ) → W}
    (hΦ : Integrable Φ) :
    Integrable (fun g : G E (1 : n → ℤˣ) ↦ ∫ γ : V.Γ, Φ (γ • g) ∂count) V.quotMeasure ∧
      ∫ g : G E (1 : n → ℤˣ), ∫ γ : V.Γ, Φ (γ • g) ∂count ∂V.quotMeasure =
        ∫ g : G E (1 : n → ℤˣ), Φ g := by
  obtain ⟨h_prod, h_eq⟩ := (measurePreserving_orbitMeasure (ν := count (α := V.Γ))).fubini hΦ
  exact ⟨h_prod.integral_prod_left, h_eq⟩

end Space

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.SemilocalProducts
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of completions at finite sets of places and approximation of adeles by elements of E

Let `S` be a finite set of finite places of the number field `E`. The ring `New.LocProd S` is the
product of the completions `E_w` for `w ∈ S`, and `O` is the product of their rings of integers. The
file relates `New.LocProd S` to the finite adeles through the projection `New.evalPlaces S` and the
extension by zero `New.adeleOfLocal S`. It computes the projection of Haar measure and the
generalized index of an element of `New.LocProd S`, and it bounds the zeta function of `O`. For a CM
field `E` and `S` stable under conjugation it defines the involution of `New.LocProd S`.

## Main definitions and results

* `New.exists_principal_near_of_mem_differentIdeal`: approximation of an adele by an element of `E`.
* `New.integralOff`, `New.locProd_O_eq_map_evalPlaces`, `New.map_evalPlaces_restrict_volume`: the
  adeles integral off `S`, and the effect of the projection `New.evalPlaces S` on the integral
  adeles `New.Ô E` and on Haar measure.
* `New.idealZeta_locProd_le`, `New.genIndex_eq_inv_prod_norm`, `New.sqrt_genIndex_le_prod_norm`: the
  zeta function of `O` and the generalized index.

Notions from other files:
* `𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of those integral at every place.
* `New.LocField w`, `New.LocInt w`: the completion `E_w` at the finite place `w` and its integers.
* `New.genIndex a`: the inverse of the factor by which the unit `a` scales Haar measure, and `0` if
  `a` is not a unit.
* `Φ w`: the chosen complex embedding of `E` at the infinite place `w`, given by
  `New.PlaceEmbedding E`, which is part of `New.CMType E`.
* `New.HasPrimitiveRoot5040 E`: the CM field `E` contains a primitive `5040`-th root of unity.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` for sources.
-/

noncomputable section

/-!
## Effective approximation of adeles by elements of E

`New.exists_principal_near_of_mem_differentIdeal`: every adele of the CM field `E` differs from an
element of `E` by an adele that is integral at the finite places and of explicitly bounded size at
the infinite ones. The bound comes from the covering radius of the dual of the lattice `𝓞 E`.
-/

namespace New

/-!
## Projection to finitely many places and extension by zero

For a finite set `P` of finite places, `New.evalPlaces P` sends a finite adele to its components in
the product `New.LocProd P` of the completions at `P`, and `New.adeleOfLocal P` extends such
components by zero. Both are continuous, `evalPlaces P ∘ adeleOfLocal P` is the identity
(`New.evalPlaces_adeleOfLocal`), and `adeleOfLocal P ∘ evalPlaces P` is multiplication by the
idempotent `New.idem P` (`New.adeleOfLocal_evalPlaces`).
-/

/-!
## Measure, zeta function and generalized index of the product of completions

Here `O` is the subring `New.SemilocalField.O` of `New.LocProd S`, the product of the rings of
integers; it is compact, open and of volume one. The units of `New.LocProd S` embed openly into
`New.LocProd S` (`IsOpenUnits`). For `S` stable under conjugation, `New.LocProd S` has a continuous
involution, and `O` satisfies `New.IsAdelic` under `New.HasPrimitiveRoot5040 E`: it is open,
compact, stable under `star` and a valuation pair, and it contains a skew unit and an element of
norm `-1`.
-/

section SemilocalPlace

open _root_.GRHReadable.New.Filling _root_.NumberField _root_.NumberField.FinitePlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.Pi _root_.MeasureTheory.Pi _root_.Pointwise _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.GRHReadable.Finset _root_.Finset

variable {E : Type} [Field E] [NumberField E] (S : Finset (FinPlace E))

/-! ### Zeta function and measure -/

/-! ### The generalized index and the product formula -/

/-! ### The involution -/

variable [IsCMField E] [S.StarStable]

/-- For `S` stable under complex conjugation, extension by zero commutes with conjugation. -/
lemma adeleOfLocal_star (x : LocProd S) : adeleOfLocal S (star x) = star (adeleOfLocal S x) := by
  -- Write `x = evalPlaces S y`. The map `adeleOfLocal S ∘ evalPlaces S` multiplies by `idem S`,
  -- which `star` fixes because `S` is stable under `star`.
  have hS : star ⁻¹' (S : Set (FinPlace E)) = S :=
    Set.ext fun w ↦ ⟨fun hw ↦ by simpa using star_mem_of_starStable hw, star_mem_of_starStable⟩
  obtain ⟨y, rfl⟩ : ∃ y : 𝔸f E, evalPlaces S y = x := ⟨_, evalPlaces_adeleOfLocal S x⟩
  rw [star_evalPlaces, adeleOfLocal_evalPlaces, adeleOfLocal_evalPlaces, star_mul', star_idem, hS]

end SemilocalPlace

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerLevels
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer cocycles, N-units, split places and the equivariant S-unit theorem

This file prepares the counting of Selmer groups over a number field `K`. Here `G` is the profinite
Galois group of an algebraically closed field `Ω` over `K`, and finite places of `Ω` are valuation
subrings (`ClosurePlace`), and `B N` is the valuation of `N` at `B`. `New.DiscreteUnits Ω` is `Ωˣ`
written additively, and `New.Z1` are the continuous 1-cocycles.

## Main definitions and results

* `New.IsLargeLevel.sUnits`, `New.IsLargeLevel.fixedSUnits`, `New.IsLargeLevel.fixedSUnitsRep`: the
  `N`-units of `Ω`, those fixed by an open normal subgroup `U`, and the latter as a representation
  of `G ⧸ U`.
* `New.selmerZ1`: cocycles with local conditions.
* `New.IsLargeLevel.SplitPlaces`: a family of distinct primes outside `N`, each with a Frobenius
  element in `U`. Here `N` is adapted to `U`: inertia above primes not dividing `N` lies in `U`, and
  the primes dividing `N` generate the class groups of the number fields between `K` and the fixed
  field of `U`.
* `New.IsLargeLevel.dirichlet_fixedSUnits`: for an open normal subgroup `Q` of `G`, the `N`-units of
  the fixed field of `Q`, times `ℤ`, form a finitely generated group of rank at most the number of
  places of that field above `N` and infinity, and have linearly independent equivariant additive
  maps to `ℝ` indexed by these places.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.IsPlaceOver`: the valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `New.IsFrob`: for a given q, σ stabilises A and σx ≡ x^q modulo the maximal ideal of A for every x
  in A.
* `New.inertiaAbove`: for a set S of primes of K, the union of the inertia groups in Gal(Ω/K) of all
  valuation subrings of Ω over a prime in S.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

noncomputable section

namespace New

variable {G K R X : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
  (m N : ℕ) [NeZero m] [MulAction G X]
  (I : Set G) {M : DiscreteModule R G} (x : Z1 M.ρ) (V : DiscreteModule R Gal(Ω/K)) {v : FinPlace K}
  {B : ClosurePlace} (U : OpenNormalSubgroup G)

open _root_.NeZero _root_.NumberField _root_.Pointwise _root_.MulSemiringAction _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.QuotientGroup

/-! ### Inertia, places above `N` and cocycles -/

/-- The element `γ` of `G` acts as a standard generator of tame inertia of order `m` at the
valuation subring `A`: it lies in the inertia group of `A`, and, for some uniformiser `π` of `K`
for `A` and some `m`-th root `y` of `π`, the quotient `γ y / y` is the fixed primitive `m`-th root
of unity `New.rootPowHom Ω m 1`. -/
def IsTameGeneratorFor (A : ClosurePlace) (γ : G) : Prop :=
  γ ∈ inertiaGroup G A ∧
  ∃ (π : Kˣ) (y : DiscreteUnits Ω),
    -- `π` is a uniformiser, `y ^ m = π`, and `γ y / y` is the fixed primitive `m`-th root of
    -- unity, written additively
    IsUniformiser A π.1 ∧
    m • y = ↑(DiscreteUnits.ofBase G Ω (Additive.ofMul π)) ∧
    unitsRep γ y - y = (rootPowHom Ω m).1 1

/-! ### Selmer cocycles, `N`-units and split places -/

/-- The Selmer cocycles: the submodule of continuous 1-cocycles `x : Gal(Ω/K) → V` that satisfy
three conditions. (a) `x g = 0` for every `g` in the inertia group of a place over a prime outside
`S ∪ P`. (b) For every prime `v ∈ S`, the restriction of `x` to the decomposition group of the
chosen valuation subring `A v` lies in the given submodule `L v` of functions on that group.
(c) `x c = 0` for every complex conjugation `c`. The conditions are put on cocycles, not on
cohomology classes. -/
def selmerZ1 (S : Set (FinPlace K)) (A : FinPlace K → ClosurePlace)
    (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → V)) (P : Set (FinPlace K)) :
    Submodule R (Gal(Ω/K) → V) :=
  Z1 V.ρ ⊓
    -- (a) the values on the inertia groups above the primes outside `S ∪ P` are zero
    Submodule.pi (inertiaAbove (S ∪ P)ᶜ) ⊥ ⊓
    -- (b) for `v ∈ S`, the restriction to the decomposition group of `A v` lies in `L v`
    (Submodule.comap
        (LinearMap.pi fun v ↦ LinearMap.funLeft R V (decompGroup Gal(Ω/K) (A v)).subtype)
        (Submodule.pi S L) ⊓
      -- (c) the values at complex conjugations are zero
      Submodule.pi {c : Gal(Ω/K) | IsComplexConj c} ⊥)

end New

/-!
## Places above N and infinity and the equivariant unit theorem

For an open normal subgroup `Q` of `G`, `New.IsLargeLevel.fixedSUnits N Q` is the group of `N`-units
of `Ω` fixed by `Q`, written additively, with its action of `G ⧸ Q`. The unit theorem is stated for
its product with `ℤ`: this summand shifts all the logarithms at infinity at once and makes up for
the `- 1` in Dirichlet's rank.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.Relations
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations at split primes

Let `M` be a discrete Galois module with local conditions at a finite set `S` of primes; `Z(P)`
(`cocycles P`) is the group of cocycles allowed at each prime of `S`, zero at complex conjugations,
unramified outside `S ∪ P`. A relation is a function on an open normal subgroup `U` with values in
the dual of `M` that has the properties of the restriction of a dual cocycle, among them the
reciprocity law at primes that are split for `U`. The module of relations takes the place of the
dual Selmer group: at a split prime where the relation `y` is unramified, `y(φ)(z(γ))` is the local
pairing of `y` with a cocycle `z`.

* `New.SplitPrime`, `New.RelationSetting`: split primes, and the module with its local conditions.
* `New.RelationSetting.relations`: the relations off a finite set `T`; there are finitely many if
  `M` is finite.
* `New.RelationSetting.exists_splitPlaces_forall_exists_mem_relations`: one family of split primes
  gives relations at all split primes.
* `New.RelationSetting.exists_card_cocycles_le`: a lower bound for the number of relations.

Notions from other files:
* `New.IsLargeLevel.SplitPlaces`: a family `s` of distinct primes `s.v i` prime to a level `q`, with
  Frobenius elements `s.φ i` in `U` at places `s.valuationSubring i` above `s.v i`; inertia at the
  primes prime to `q` lies in `U`, and `I` is the union of the inertia groups above those primes not
  in the family. Its property `FrobeniiDetectRoots` says that an `m`-th root of a `q`-unit of the
  field of `U` that all `s.φ i` fix is fixed by `U`.
* `New.IsLargeLevel.fixedSUnits q U`: the `q`-units of the field of `U`; `New.unitsRep` is the
  Galois action on `Ωˣ`, written additively.
* `New.cyclotomicCharMod`: the cyclotomic character modulo `m`.

## Relation to the literature

Part of a known result: Greenberg–Wiles formula, as a lower bound for the dual side. See
`Lib.ClassField.GreenbergWiles.CocycleCounts`. Source: Darmon, Diamond, Taylor, Fermat's Last
Theorem, Theorem 2.19; the case that is used is proved here.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.commutatorElement

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]

/-- A place above a prime of `K`, with a Frobenius element in the open normal subgroup `U` and a
tame generator of inertia modulo `m`. The Frobenius element is arithmetic; passing to its inverse
only changes the sign of each relation. That the prime avoids a given finite set is imposed where
the structure is used. -/
structure SplitPrime (m : ℕ) [NeZero m] (U : OpenNormalSubgroup Gal(Ω/K)) where
  /-- The prime of `K`. -/
  prime : FinPlace K
  /-- The place of `Ω` above it. -/
  place : ClosurePlace
  /-- The place lies above the prime. -/
  isPlaceOver : IsPlaceOver place prime
  /-- The Frobenius element. -/
  frob : Gal(Ω/K)
  /-- `frob` is a Frobenius element at the place. -/
  isFrob : IsFrob place prime.q frob
  /-- `frob` lies in `U`; where inertia above `prime` lies in `U`, this says that `prime` splits in
  its field. -/
  frob_mem : frob ∈ U
  /-- The inertial element. -/
  tameGenerator : Gal(Ω/K)
  /-- `tameGenerator` multiplies an `m`-th root of a uniformiser by the fixed root of unity. -/
  isTameGeneratorFor : IsTameGeneratorFor (K := K) m place tameGenerator

/-- The setting for relations among values of cocycles at split primes: a module `M` killed by `m`
and fixed by complex conjugations, an open normal subgroup `U` (`subgroup`) that fixes `M` and the
`m`-th roots of unity, and local conditions on a finite set `S` (`localPrimes`) of primes outside
which `M` is unramified. In addition `U` contains no complex conjugation. The number `m` need not be
a prime power, `S` need not contain the primes above `m`, and a local condition is a module of
functions, whose cocycles form the group `A_v`. -/
structure RelationSetting (M : DiscreteModule R Gal(Ω/K)) (m : ℕ) [NeZero m] where
  /-- The module is killed by `m`. -/
  nsmul_eq_zero (a : M) : m • a = 0
  /-- The open normal subgroup. -/
  subgroup : OpenNormalSubgroup Gal(Ω/K)
  /-- `U` fixes the module. -/
  apply_eq_of_mem : ∀ g ∈ subgroup, ∀ a : M, M.ρ g a = a
  /-- `U` fixes the `m`-th roots of unity. -/
  cyclotomicCharMod_eq_one : ∀ g ∈ subgroup, cyclotomicCharMod Ω m g = 1
  /-- `U` contains no complex conjugation. -/
  notMem_of_isComplexConj {c : Gal(Ω/K)} : IsComplexConj c → c ∉ subgroup
  /-- Complex conjugations fix the module. -/
  ρ_eq_one_of_isComplexConj {c : Gal(Ω/K)} : IsComplexConj c → M.ρ c = 1
  /-- The finite set of primes with local conditions. -/
  localPrimes : Finset (FinPlace K)
  /-- The module is unramified outside `S`. -/
  unramified : ∀ g ∈ inertiaAbove (localPrimes : Set (FinPlace K))ᶜ, M.ρ g = 1
  /-- A place of `Ω` above each prime. -/
  place : FinPlace K → ClosurePlace
  /-- The place lies above the prime. -/
  isPlaceOver (v : FinPlace K) : IsPlaceOver (place v) v
  /-- The local condition: the functions on the decomposition group that are allowed. -/
  allowed (v : FinPlace K) : Submodule R (decompGroup Gal(Ω/K) (place v) → M)
  /-- Local coboundaries are allowed. -/
  coboundary_le : ∀ v ∈ localPrimes, (coboundaryMap
    (M.restrictTo (decompGroup Gal(Ω/K) (place v))).ρ).range ≤ allowed v

namespace RelationSetting

variable {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)

/-- The group `Z(P)` of the cocycles that are allowed at each prime of `S`, vanish at complex
conjugations and are unramified outside `S ∪ P`. -/
abbrev cocycles (P : Set (FinPlace K)) : Submodule R (Gal(Ω/K) → M) :=
  selmerZ1 M D.localPrimes D.place D.allowed P

/-- A relation off the finite set `T`: a continuous equivariant homomorphism `y` from `U` to
`Hom(M, ℚ/ℤ)`, extended by zero and unramified outside `T`, whose values at Frobenius elements give
a linear relation among the values of cocycles at tame generators. By global duality, the
restriction to `U` of a dual cocycle has these properties if `T` contains `S` and the primes above
`m`. -/
structure IsRelation (T : Finset (FinPlace K)) (y : Gal(Ω/K) → CharacterModule M) : Prop where
  /-- `y` is continuous for the discrete topology. -/
  isLocallyConstant : IsLocallyConstant y
  /-- `y` is extended by zero outside `U`. -/
  eq_zero_of_notMem : ∀ g ∉ D.subgroup, y g = 0
  /-- `y` is a homomorphism on `U`. -/
  map_mul : ∀ a ∈ D.subgroup, ∀ b ∈ D.subgroup, y (a * b) = y a + y b
  /-- `y (g u g⁻¹) = cyc(g) · y u ∘ g⁻¹`. -/
  map_conj (g : Gal(Ω/K)) : ∀ u ∈ D.subgroup, ∀ a : M,
    y (g * u * g⁻¹) a = (cyclotomicCharMod Ω m g : ZMod m).val • y u (M.ρ g⁻¹ a)
  /-- `y` is unramified outside `T`. -/
  unramified : ∀ τ ∈ inertiaAbove (T : Set (FinPlace K))ᶜ, y τ = 0
  /-- Reciprocity at every finite family of distinct split primes outside `T`. -/
  sum_eq_zero {J : Type} [Fintype J] (p : J → SplitPrime m D.subgroup) :
    Injective (fun j : J ↦ (p j).prime) → (∀ j : J, (p j).prime ∉ T) →
    ∀ z ∈ D.cocycles (Set.range fun j : J ↦ (p j).prime),
      ∑ j : J, y (p j).frob (z (p j).tameGenerator) = 0

/-- The module of relations off `T`. It takes the place of the group `Z*` of dual cocycles: only the
restrictions to `U` of dual cocycles are used, and only through the properties in `IsRelation`; the
set `T` may be larger than `S`. -/
def relations (T : Finset (FinPlace K)) : Submodule R (Gal(Ω/K) → CharacterModule M) where
  carrier := {y : Gal(Ω/K) → CharacterModule M.V | D.IsRelation T y}
  zero_mem' :=
    { isLocallyConstant := .const 0
      eq_zero_of_notMem := fun _ _ ↦ rfl
      map_mul := fun _ _ _ _ ↦ (add_zero _).symm
      map_conj := fun _ _ _ _ ↦ (nsmul_zero _).symm
      unramified := fun _ _ ↦ rfl
      sum_eq_zero := fun _ _ _ _ _ ↦ sum_const_zero }
  add_mem' {y y'} hy hy' :=
    { isLocallyConstant := hy.isLocallyConstant.add hy'.isLocallyConstant
      eq_zero_of_notMem := fun g hg ↦ by
        simp [hy.eq_zero_of_notMem g hg, hy'.eq_zero_of_notMem g hg]
      map_mul := fun a ha b hb ↦ by
        simp [hy.map_mul a ha b hb, hy'.map_mul a ha b hb, add_add_add_comm]
      map_conj := fun g u hu a ↦ by
        change y (g * u * g⁻¹) a + y' (g * u * g⁻¹) a =
          (cyclotomicCharMod Ω m g : ZMod m).val • (y u (M.ρ g⁻¹ a) + y' u (M.ρ g⁻¹ a))
        rw [hy.map_conj g u hu, hy'.map_conj g u hu, nsmul_add]
      unramified := fun τ hτ ↦ by simp [hy.unramified τ hτ, hy'.unramified τ hτ]
      sum_eq_zero := fun p hp hT z hz ↦ by
        change ∑ j, (y (p j).frob (z (p j).tameGenerator) + y' (p j).frob (z (p j).tameGenerator)) =
          0
        simp [sum_add_distrib, hy.sum_eq_zero p hp hT z hz, hy'.sum_eq_zero p hp hT z hz] }
  smul_mem' r y hy :=
    { isLocallyConstant := hy.isLocallyConstant.comp (r • ·)
      eq_zero_of_notMem := fun g hg ↦ by simp [hy.eq_zero_of_notMem g hg]
      map_mul := fun a ha b hb ↦ by simp [hy.map_mul a ha b hb]
      map_conj := fun g u hu a ↦ by simp [hy.map_conj g u hu]
      unramified := fun τ hτ ↦ by simp [hy.unramified τ hτ]
      sum_eq_zero := fun p hp hT z hz ↦ by
        simpa using hy.sum_eq_zero p hp hT (r • z) (Submodule.smul_mem _ r hz) }

/-- Membership in `relations T` is the predicate `IsRelation T`. -/
@[simp] lemma mem_relations {T : Finset (FinPlace K)} {y : Gal(Ω/K) → CharacterModule M} :
    y ∈ D.relations T ↔ D.IsRelation T y := Iff.rfl

end RelationSetting

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.AlgebraicValues
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Values of algebraic Hecke characters

An algebraic Hecke character of a number field `K` is a character of the finite ideles with open
kernel that is `∏ τ, τ x ^ (-n τ)` on `Kˣ`, for integers `n τ` indexed by the complex embeddings of
`K`. Over a CM field, a unitary Hecke character of suitable type becomes algebraic after a twist by
a half-integral power of the absolute value. This is applied to the base change `y ↦ μ (y / ȳ)` of a
character `μ` of `U(1)(𝔸)` with a weight, and to `υ |·| ^ (-1 / 2)`, with `υ` the splitting
character of the Weil data.

## Main definitions and results

* `New.AlgHeckeChar.exists_pow_eq_prod`, `New.AlgHeckeChar.norm_map_eq_sqrt_finIdeleAbs_zpow`,
  `New.AlgHeckeChar.norm_padic_eq_prod`, `New.AlgHeckeChar.conjugateBy`: powers, complex and
  `p`-adic absolute values and conjugates of the values of an algebraic Hecke character.
* `New.IsHeckeOfType.toAlgebraic`: the algebraic character `ψ |·|^{k/2}` of infinity type `m`, for
  `ψ` of type `m (Φ w) - m (Φ̄ w)` with `m (Φ w) + m (Φ̄ w) = k` at every infinite place `w`.
* `New.AutChar.HasWeight.isHeckeOfType`: if `ν` has weight `e`, its base change has type `2 • e`.
* `New.AutChar.HasWeight.baseChangeAlgebraic`: this base change as an algebraic Hecke character.
* `New.AutChar.HasWeight.norm_map_eq_one`, `New.AutChar.HasWeight.norm_padic_eq_prod`: at a point
  `u` of `U(1)(𝔸)` with archimedean part `1`, the conjugates of the value `μ u` of a character of
  weight `e` have modulus `1`, and its absolute value under `ι : ℂ →+* ℂ_[p]` is
  `∏ τ, ‖u_τ‖ ^ (-e τ)`, with `u_τ` the component of `u` at the prime induced by `ι ∘ Φ τ`.
* `New.WeilData.chiFinAlgebraic`: the character `υ |·|^{-1/2}` as an algebraic Hecke character.

Notions from other files:
* `New.IsHeckeOfType`: The character ψ of the finite ideles is the finite part of a Hecke character
  of type n: its kernel is open and ψ(x) ∏_w (Φ_w(x)/|Φ_w(x)|)^{n_w} = 1 on K^×.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.
* `New.adeleExtension` σ: the extension of an embedding σ of E into `ℂ_[p]` to the finite adeles,
  through the prime that σ induces.

## Relation to the literature

Known result: the values of characters of type A₀. Source: A. Weil, On a certain type of characters
of the idèle-class group of an algebraic number-field (1956).
-/

noncomputable section

namespace New

/-!
## Values of algebraic Hecke characters

An element `θ` of `New.AlgHeckeChar K` is a pair of a character `θ.val.fst` of the finite ideles
with open kernel and exponents `n τ = θ.val.snd.toAdd τ`, one for each complex embedding `τ` of `K`,
such that the character is `∏ τ, τ x ^ (-n τ)` on `Kˣ`.
-/

/-! ## Algebraic characters from unitary Hecke characters of a CM field -/

/-! ## Characters of U(1) with a weight -/

/-! ## The character `υ |·| ^ (-1 / 2)` on finite ideles -/

namespace WeilData

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Variety

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- For an embedding `ι` of `ℂ` into `ℂ_[p]`, the `p`-adic absolute value of
`υ(x) |x| ^ (-1 / 2)` is the product over the infinite places `v` of the absolute values of `x`
under the extension to the finite adeles of `y ↦ ι (Φ v ȳ)`, the embedding `weightEmbedding ι v`. -/
lemma norm_map_chiFin {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (x : (𝔸f E)ˣ) :
    ‖ι (chiFin x)‖ = ∏ v : InfinitePlace E, ‖adeleExtension (weightEmbedding ι v) x.val‖ := by
  rw [← chiFinAlgebraic_apply, chiFinAlgebraic.norm_padic_eq_prod, prod_embeddings_eq_prod_pairs]
  refine prod_congr rfl fun v _ ↦ ?_
  -- The exponents are `0` on the CM type and `-1` on its conjugate.
  have h_emb : ι.comp (star (Φ v)) = weightEmbedding ι v := by
    ext y
    simp [starRingEnd_apply (R := E), map_star_complex]
  simp [chiFinAlgebraic_exponent v, h_emb]

end WeilData

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeGL
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke operators of GL_n at a finite place and local criteria for principal level

Let w be a finite place with uniformiser ϖ, let K = `New.localIntGL` = GL_n(O_w), and let k_w be the
residue field. `New.basicDoubleCoset` n w j is the set of g with g and ϖ g⁻¹ integral and det g of
order j. T_j = `New.heckeGL` is the action of its indicator function with vol K = 1. On K-fixed
vectors, T_j is computed as a sum over subspaces of k_w^n, and T_i and T_j are related when
n = i + j.

## Main definitions and results

* `New.basicCosetRep`, `New.basicDoubleCoset_eq`: a representative for each subspace;
  `New.basicDoubleCoset` is one double coset.
* `New.heckeGL_eq_sum`: on K-fixed vectors, T_j is a sum over the subspaces of dimension j.
* `New.heckeGL_dual`: for n = i + j, T_j is ϖ times the operator of the inverse coset of T_i.
* `New.sub_one_mem_span_iff_atPlace`: for an integral point, a congruence modulo `a` is tested at
  the primes dividing `a`.
* `New.inf_supportedOn_le_principalLevel`: integral points supported on primes that, with their
  conjugates, do not divide `a` have principal level `a`.
* `New.block_embFin`: the block matrix `diag (γ, 1)`, relabelled along `ε`, commutes with the
  embedding into finite adeles.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K.
* `New.heckeFun`: For a function f on G, the operator ∑ f(g)π(g), summed over chosen representatives
  g of G/K (zero if infinitely many terms are nonzero): the action of f for vol K = 1.
* `New.U.block`: The block diagonal embedding U(1_m) × U(1_l) → U(1_n) of unitary groups of identity
  matrices, along a bijection of the disjoint union of m and l with n.

## Relation to the literature

Known result: the decomposition of the double coset of diag(ϖ 1_j, 1) in GL_n(E_w) into single
cosets, indexed by the subspaces of dimension j of k_w^n.

See also `Lib.Adelic.Unitary.CongruenceLevels`.
-/

noncomputable section

/-!
## Basic double cosets of GL_n at a place, indexed by subspaces

For g in `New.basicDoubleCoset` n w j, the coset K g is determined by the kernel of g mod w
(`New.residueKer`), a subspace of k_w^n of dimension j. Every such subspace occurs.

Valuations are multiplicative: `v x ≤ 1` means integral and `v ϖ = exp (-1)`.
-/

section HeckeGL

open _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing _root_.Module _root_.Matrix.Module _root_.Valued _root_.DoubleCoset _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.WithZero _root_.Projectivization

namespace New

variable {n : Type*} {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  {w : FinPlace E} [CommRing A] [AddCommGroup W] [Module A W]
  {π : Representation A (GL n (LocField w)) W} {j : ℕ} {g : GL n (LocField w)} {i : ℕ}
  {g' : GL n (LocField w)} {m : Type*} {ϖ : (LocField w)ˣ} {z : Matrix m n (LocField w)}
  (U : Submodule (ResField w) (n → ResField w))

attribute [local simp] WithZero.exp_neg

/-! ### Reduction of matrices and the kernel of the reduction -/

/-! ### The double cosets and their parametrisation by subspaces -/

/-- The representative `New.basicCosetRep` U lies in `basicDoubleCoset` d with d = dim U, that is,
in GL_n(O_w) diag(ϖ 1_d, 1) GL_n(O_w). The kernel of its reduction modulo w is U. -/
lemma basicCosetRep_mem_and_residueKer_eq :
    basicCosetRep U ∈ basicDoubleCoset n w (finrank (ResField w) U) ∧
    residueKer (basicCosetRep U).val = U :=
  ⟨basicCosetRep_mem_basicDoubleCoset U, residueKer_basicCosetRep U⟩

lemma le_card_of_mem_basicDoubleCoset (hg : g ∈ basicDoubleCoset n w j) :
    j ≤ Fintype.card n := by
  simp [← finrank_residueKer hg, ← card_sub_rank_eq_finrank_ker]

/-- The space k_w^n over the finite residue field has finitely many subspaces. -/
instance instFintypeSubmoduleResFieldForall : Fintype (Submodule (ResField w) (n → ResField w)) := .ofFinite _

lemma transposeGL_mem_basicDoubleCoset :
    transposeGL g ∈ basicDoubleCoset n w j ↔ g ∈ basicDoubleCoset n w j := by
  simp only [basicDoubleCoset, Set.mem_ofPred_eq]
  -- Transposing permutes the entries of `g` and of `g⁻¹` and keeps the determinant.
  refine and_congr forall_comm (and_congr forall_comm ?_)
  simp

/-! ### The Hecke operators on vectors fixed by GL_n(O_w) -/

/-- The function g ↦ 1_D(g⁻¹), D = `New.basicDoubleCoset` n w j, is invariant under right
multiplication by GL_n(O_w). -/
lemma indicator_basicDoubleCoset_mul_inv (j : ℕ) (g : GL n (LocField w)) (k : localIntGL n w) :
    (basicDoubleCoset n w j).indicator (1 : GL n (LocField w) → A) (g * k)⁻¹ =
      (basicDoubleCoset n w j).indicator 1 g⁻¹ := by
  simp

/-- Let x be fixed by K = GL_n(O_w), and let D = `New.basicDoubleCoset` j, which is K diag(ϖ 1_j, 1)
K for j ≤ n. Then the Hecke operator `heckeFun` of the function g ↦ 1_D(g⁻¹) sends x to ∑_U
π(γ_U⁻¹)x. The sum runs over the j-dimensional subspaces U of k_w^n (k_w the residue field), and
γ_U = `New.basicCosetRep` U is the chosen element of D whose reduction modulo w has kernel U. -/
lemma heckeFun_basicDoubleCoset_inv {x : W} (hx : x ∈ levelSpace (A := A) π (localIntGL n w)) :
    heckeFun π (localIntGL n w) (fun g : GL n (LocField w) ↦
      (basicDoubleCoset n w j).indicator 1 g⁻¹) x =
      ∑ U ∈ {U : Submodule (ResField w) (n → ResField w) | finrank (ResField w) U = j},
        π (basicCosetRep U)⁻¹ x := by
  -- The elements `(basicCosetRep U)⁻¹`, `dim U = j`, represent the cosets `g⁻¹ localIntGL` with `g`
  -- in the double coset, because such a coset is determined by `residueKer g`, and
  -- `residueKer (basicCosetRep U) = U`.
  have h_coset_iff {i : ℕ} {g : GL n (LocField w)} (U : Submodule (ResField w) (n → ResField w))
      (hg : g ∈ basicDoubleCoset n w i) :
      (↑(basicCosetRep U)⁻¹ : GL n (LocField w) ⧸ localIntGL n w) = ↑g⁻¹ ↔
        U = residueKer g.val := by
    rw [QuotientGroup.eq, inv_inv, mul_inv_mem_localIntGL_iff (basicCosetRep_mem_basicDoubleCoset U)
      hg, residueKer_basicCosetRep U]
  let S : Finset (Submodule (ResField w) (n → ResField w)) := {U | finrank (ResField w) U = j}
  -- Distinct subspaces give distinct cosets.
  have h_inj :
      InjOn (fun U ↦ (↑(basicCosetRep U)⁻¹ : GL n (LocField w) ⧸ localIntGL n w))
        (SetLike.coe S) := by
    intro U _ V _ h_eq
    rw [(h_coset_iff U (basicCosetRep_mem_basicDoubleCoset V)).mp h_eq, residueKer_basicCosetRep]
  -- The coset of `g⁻¹` is represented by the subspace `residueKer g`, which has dimension `j`.
  have h_cover : ∀ g : GL n (LocField w), (basicDoubleCoset n w j).indicator 1 g⁻¹ ≠ (0 : A) →
      ∃ U ∈ S, (↑(basicCosetRep U)⁻¹ : GL n (LocField w) ⧸ localIntGL n w) = g := by
    refine inv_surjective.forall.mpr fun g h_ne ↦ ?_
    have hg : g ∈ basicDoubleCoset n w j := by simpa using mem_of_indicator_ne_zero h_ne
    exact ⟨residueKer g.val, by simp [S, finrank_residueKer hg], (h_coset_iff _ hg).mpr rfl⟩
  -- `heckeFun_eq_sum` sums over these representatives; the indicator is `1` at each of them.
  calc heckeFun π (localIntGL n w) (fun g ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹) x
      = ∑ U ∈ S, (basicDoubleCoset n w j).indicator 1 ((basicCosetRep U)⁻¹)⁻¹ •
          π (basicCosetRep U)⁻¹ x :=
        (heckeFun_eq_sum (f := fun g ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹)
          (indicator_basicDoubleCoset_mul_inv j) hx h_inj h_cover).right
    _ = ∑ U ∈ S, π (basicCosetRep U)⁻¹ x := by
        refine sum_congr rfl fun U hU ↦ ?_
        obtain rfl : finrank (ResField w) U = j := by simpa [S] using hU
        simp [basicCosetRep_mem_basicDoubleCoset]

/-- Let T_j = `heckeGL` j be the Hecke operator of the double coset K diag(ϖ 1_j, 1) K,
K = GL_n(O_w). On a K-fixed vector x, T_j x is the sum of π(γ_Uᵀ) x over the j-dimensional subspaces
U of k_w^n. Here γ_U = `New.basicCosetRep` U is the chosen element of that double coset whose
reduction modulo w has kernel U. -/
lemma heckeGL_eq_sum {x : W} (hx : x ∈ levelSpace (A := A) π (localIntGL n w)) :
    heckeGL π j x =
      ∑ U ∈ {U : Submodule (ResField w) (n → ResField w) | finrank (ResField w) U = j},
        π (transposeGL (basicCosetRep U)) x := by
  classical
  -- Twist `π` by the inverse transpose `invTransposeGL`, which preserves `localIntGL`, and apply
  -- `heckeFun_basicDoubleCoset_inv` to the twist, which sends `(basicCosetRep U)⁻¹` to
  -- `π (transposeGL (basicCosetRep U))`.
  have hx' : x ∈ levelSpace (π.comp invTransposeGL.toMonoidHom) (localIntGL n w) := by simp_all
  have h_Kw (g : GL n (LocField w)) : invTransposeGL g ∈ localIntGL n w ↔ g ∈ localIntGL n w := by
    simp
  -- `invTransposeGL` is an involution by definition.
  have h_twist (g : GL n (LocField w)) :
      π g x = (π.comp invTransposeGL.toMonoidHom) (invTransposeGL g) x :=
    rfl
  -- The inverse transpose of `g⁻¹` is the transpose of `g`, which lies in the same double coset.
  have h_indicator (g : GL n (LocField w)) :
      (basicDoubleCoset n w j).indicator (1 : GL n (LocField w) → A) g =
        (basicDoubleCoset n w j).indicator 1 (invTransposeGL g)⁻¹ :=
    if_congr transposeGL_mem_basicDoubleCoset.symm rfl rfl
  calc heckeGL π j x
    _ = heckeFun (π.comp invTransposeGL.toMonoidHom) (localIntGL n w)
        (fun g ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹) x :=
      heckeFun_comp (f := fun g ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹)
        invTransposeGL.toMonoidHom (indicator_basicDoubleCoset_mul_inv j) hx'
        (isHeckeFunction_basicDoubleCoset j).left invTransposeGL.surjective h_Kw h_twist h_indicator
    _ = _ := heckeFun_basicDoubleCoset_inv hx'

end New

end HeckeGL

/-! ## Local criteria for principal level and block embeddings -/

section PrincipalLevelCriteria

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued

namespace New

variable {E n n' : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  [Fintype n'] {a : 𝓞 E}

/-- Let `γ` be in the unitary group `U` (`New.U`) of the standard space of `E` with basis `n`.
Form the block matrix `diag (γ, 1)`, relabelled along `ε : n ⊕ Unit ≃ n'` by `New.U.block`. This
block construction commutes with the embedding into the finite adelic group: on the left
`New.Space.embFin`, on the right `New.stdEmbFin`. -/
lemma block_embFin {E : Type} [Field E] [CMType E]
    [DecidableEq n'] (ε : n ⊕ Unit ≃ n') (γ : U (stdSpace E n).J) :
    U.block ε ((stdSpace E n).embFin γ, 1) = stdEmbFin (U.block ε (γ, 1)) := by
  -- Compare the matrices in `GL n' (𝔸f E)`; the right side is the image of the block matrix of `γ`
  -- (`stdSpace_embFin`).
  apply Subtype.ext
  refine (Units.ext ?_).trans (stdSpace_embFin _).symm
  -- Entrywise, both are `diag (γ, 1)` with entries mapped to the finite adeles.
  simp [U.block_val, stdSpace_embFin, ← submatrix_map, fromBlocks_map]

end New

end PrincipalLevelCriteria

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.SplitHecke
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke operators and Hecke polynomials at split places; spherical eigenvectors

Let `w` be a split finite place (`star w ≠ w`) with residue field of order `q`. Through
`New.ofSplitPlace`, the spherical Hecke operators of `GL_n(E_w)` act on representations of the
finite adelic unitary group `New.Gf`. A vector is spherical at `w` when it lies in
`New.sphericalAt`, that is, when it is fixed by the integral elements `New.maxCompactAt` supported
at `w` and `w̄`.

## Main definitions and results

* `New.heckeSplit`: the operator `T_{w,j}` of the double coset `New.basicDoubleCoset` of
  `diag (ϖ 1_j, 1)`.
* `New.heckeSplit_star`: on vectors spherical at `w`, `T_{w̄,j}` is the action at `w` of the inverse
  double coset. Hence `New.heckeSplit_dual` (`ϖ T_{w̄,i} = T_{w,n-i}` on such vectors) and
  `New.heckeSplit_adjoint` (`T_{w̄,j}` is adjoint to `T_{w,j}` on spherical vectors, for a
  `G_f`-invariant pairing).
* `New.heckeSplit_comm`: the operators at two split places commute on vectors spherical at both.
* `New.IsUnitary.le_span_joint_eigenvectors`: in a representation unitary for a form `B`
  (`B y y > 0` for `y ≠ 0`, `B (π g x) (π g y) = B x y`), a finite-dimensional stable space of
  spherical vectors is spanned by joint eigenvectors. `New.IsUnitary.le_span_hecke_eigenvectors` is
  the form for places given by a predicate.
* `New.heckePolyEval`, `New.heckePolyOp`: the Hecke polynomial `∑ (-X)^i q^(i choose 2) T_{w,i}`,
  where `i` runs from `0` to `n`, `q` is the order of the residue field at `w`, and
  `New.heckePolyOp` takes the `T_{w,i}` to be the operators `New.heckeSplit`, while
  `New.heckePolyEval` allows any coefficients `t i`.
* `New.HasHeckePolynomial`: vectors spherical at `w` (`New.sphericalAt`) on which this polynomial
  acts by given scalars.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K.
* `New.heckeFun`: For a function f on G, the operator ∑ f(g)π(g), summed over representatives g of
  G/K.
* `New.stdLevel`: The subgroup K₀ = G_f ∩ GL_n(Ô) of the finite adelic unitary group.
* `New.Gf.supportedOn`: The subgroup of G_f of elements supported on S ∪ S̄, that is, with component
  1 at every place outside S ∪ S̄; `New.Gf.trivialOn`: those with component 1 at every place in S.
* `New.localIntGL`: For a finite place w of E, the subgroup GL_n(O_w) of GL_n(E_w) of matrices that,
  with their inverses, have entries in the local integers.

## Relation to the literature

Known; see `Lib.General.LinearAlgebra.IntegralLattices` for sources.
-/

namespace New

section SplitHecke

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.New.Gf _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.RingHom

variable {n A W W' E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] [IsCMField E]
  [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
  {w u : FinPlace E} (π : Representation A (Gf E n) W) {π' : Representation A (Gf E n) W'} {v : W}

variable {π} {σ : A →+* A}

/-- The conjugate of a split place is split. -/
lemma FinPlace.IsSplit.star (hw : w.IsSplit) : (Star.star w).IsSplit := star_injective.ne hw

/-- The elements supported at `w, w̄` do not depend on which of the two places is named. -/
lemma Gf.supportedOn_star : supportedOn n {star w} = supportedOn n {w} := by aesop

/-! ### The operators on spherical vectors -/

/-! ### Joint eigenvectors in a unitary representation -/

end SplitHecke

/-! ## The Hecke polynomial at a split place -/

/-!
## Spherical eigenvectors and adjoints of the Hecke polynomial

Eigenvectors of the `T_{w,i}` and of the Hecke polynomial, equivariant maps and adjoints.
-/

section SphericalHecke

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.Polynomial _root_.NumberField

variable {E n W W' : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {π : Representation ℂ (Gf E n) W} {w : FinPlace E} {p : ℂ → ℂ} {y : W}
  {π' : Representation ℂ (Gf E n) W'} {hw : star w ≠ w} {σ : ℂ →+* ℂ} (L : W →ₛₗ[σ] W')

/-- If `∑_{i ∈ t} U ^ i • b i = Q(U) • ∑_{i ∈ s} U ^ i • a i` for all complex `U`, with `Q(0) = 1`,
then for each `r ∈ s`, `a r` is the coefficient of `X ^ r` in the power series
`Q⁻¹ * ∑_{i ∈ t} X ^ i • b i`. -/
lemma sum_coeff_invOfUnit_smul_eq {R V : Type*} [CommRing R] [Algebra R ℂ] [AddCommGroup V]
    [Module ℂ V] {a b : ℕ → V} {s t : Finset ℕ} {r : ℕ} {Q : R[X]} (hQ : Q.coeff 0 = 1) (hr : r ∈ s)
    (h_rel : ∀ U : ℂ, ∑ i ∈ t, U ^ i • b i = Q.aeval U • ∑ i ∈ s, U ^ i • a i) :
    ∑ i ∈ t,
      algebraMap R ℂ (PowerSeries.coeff r (invOfUnit Q 1 * PowerSeries.X ^ i)) • b i = a r := by
  -- Test with a linear form `f`: the relation becomes an identity of complex polynomials.
  refine Module.eval_apply_injective ℂ (LinearMap.ext fun f ↦ ?_)
  have h_poly : (∑ i ∈ t, f (b i) • .X ^ i : Polynomial ℂ) =
      Q.map (algebraMap R ℂ) * ∑ i ∈ s, f (a i) • .X ^ i := Polynomial.funext fun U ↦ by
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg f (h_rel U)
  -- Multiply by the inverse of `Q` as a power series and read the coefficient of `X ^ r`.
  have h_inv : map (algebraMap R ℂ) (invOfUnit Q 1) * map (algebraMap R ℂ) (Q : R⟦X⟧) = 1 := by
    rw [← map_mul, invOfUnit_mul (Q : R⟦X⟧) 1 (by simpa using hQ), map_one]
  -- The coefficient of `X ^ r` in `Q⁻¹ * X ^ i`, summed against `f (b i)`, is `f (a r)`.
  have h_eq : ∑ i ∈ t,
      algebraMap R ℂ (PowerSeries.coeff r (invOfUnit Q 1 * PowerSeries.X ^ i)) * f (b i) =
        f (a r) :=
    calc _ = PowerSeries.coeff r (map (algebraMap R ℂ) (invOfUnit Q 1) *
          coeToPowerSeries.ringHom (∑ i ∈ t, f (b i) • .X ^ i : Polynomial ℂ)) := by
          simp [mul_sum, mul_comm (f _), ← PowerSeries.coeff_map]
      _ = PowerSeries.coeff r (map (algebraMap R ℂ) (invOfUnit Q 1) *
          coeToPowerSeries.ringHom (Q.map (algebraMap R ℂ) * ∑ i ∈ s, f (a i) • .X ^ i)) := by
          rw [h_poly]
      _ = f (a r) := by simp [← mul_assoc, h_inv, hr]
  simpa [Algebra.smul_def] using h_eq

end SphericalHecke

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.BlochKato
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bloch–Kato crystalline cocycles: reduction modulo p^m, rank and vanishing

Let `T` be a finite free `ℤ_[p]`-module of rank d with an action `ρ` of a group Γ, and let
j = `𝒥.toGp`, given by the structure `𝒥 : New.Period.OverGp Γ p`, map Γ with open image of index n
to the absolute Galois group `New.Gp` of ℚ_p. The Bloch–Kato cocycles
Z_f(T) = `New.Period.crysCocycles ρ` are the maps Γ → T that become coboundaries over the period
ring B = `New.Period.Bmax`. χ = `New.Period.χ` is the cyclotomic character `New.cyclotomicGp`
composed with j. The file proves basic properties of Z_f(T), builds admissible extensions from
crystalline cocycles of potentially crystalline representations, studies reduction modulo p^m, and
computes the rank of Z_f(T) and its vanishing.

## Main definitions and results

* `New.Period.IsPotentiallyCrystalline.exists_hodge_basis`: for potentially crystalline T, in a
  ℤ_p-basis of T, an automorphism of B_dR^ι that makes the action of Γ coordinatewise and carries
  (B_dR^+)^ι to the lattice given by the jumps of T.
* `New.Period.extensionRep`, `New.Period.isAdmissible_extensionRep`: the extension of a trivial
  module by T given by cocycles in `New.Period.crysCocycles` is admissible along the same filter as
  T (`New.Period.IsAdmissible`).
* `New.Period.IsPotentiallyCrystalline.reducedCocycle`: for an equivariant additive map `q` from `T`
  to a discrete module `V` with kernel `p ^ m T`, the map sending a crystalline cocycle `c` to the
  continuous cocycle `q ∘ c`.
* `New.Period.crysCocycles.finrank_eq`: for potentially crystalline T, Z_f(T) is finitely generated
  over ℤ_p of rank d + n·(number of negative Hodge–Tate jumps).
* `New.Period.IsPotentiallyCrystalline.exists_coboundary_eq_smul`: for potentially crystalline T
  with positive jumps, Z_f(T) is torsion modulo coboundaries.
* `New.Period.crysCocycles.apply_eq_zero_of_cyclotomicGp`: let Γ act through χ^(−a) with a ≥ 0. Then
  crystalline cocycles vanish where the action is trivial. When a = 0 we also need j(s) to lie in
  inertia.

Notions from other files:
* `New.Period.IsPotentiallyCrystalline`: the elements of Bmax ⊗ T fixed by all g with j(g) near 1
  span Bmax ⊗ T over Bmax.
* `New.DiscreteModule`: A discrete Γ-module over R: an R-module with the discrete topology and a
  continuous R-linear action of the topological group Γ.
* `New.DiscreteModule.HoldsCorestrictions`: for a discrete Γ-module V, an open subgroup U of Γ and
  groups of cocycles Y′ ≤ Z¹(U, V) and Y ≤ Z¹(Γ, V), the group Y contains every coboundary and a
  corestriction of each y in Y′: there is a cocycle F with values in the functions Γ/U → V whose
  Shapiro image is y and whose sum over Γ/U lies in Y.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over Q̄_p (zero
  if infinite) of the γ-semilinear f : T → ℂ_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.

## Relation to the literature

Known result: Bloch–Kato finite local condition, rank formula. Here it is treated on cocycles of a
lattice in a potentially crystalline representation. The rank is counted from the fundamental exact
sequence. Local duality is not treated in this file, only the reduction of crystalline cocycles
modulo p^m. Source: S. Bloch, K. Kato, L-functions and Tamagawa numbers of motives, Grothendieck
Festschrift I (1990), Prop. 3.8, Cor. 3.8.4; J. Bellaïche, An introduction to the conjecture of
Bloch and Kato, Clay Summer School notes (2009), Prop. 2.8, Thm 2.1.
-/

noncomputable section

/-!
## Crystalline cocycles: functoriality, coboundaries and saturation

* `New.Period.crysCocycles.comp_mem`: an equivariant map carries crystalline cocycles to crystalline
  cocycles.
* `New.Period.crysCocycles.coboundary_mem`, `New.Period.crysCocycles.apply_mul`: `crysCocycles ρ`
  contains the coboundaries and, for `T` free over `ℤ_p`, consists of cocycles.
* `New.Period.crysCocycles.mem_of_smul_mem`: `crysCocycles ρ` is saturated in the maps Γ → T.
-/

namespace New.Period.crysCocycles

open _root_.Module _root_.GRHReadable.TensorProduct _root_.TensorProduct

variable {p : ℕ} {Γ R R' T T' : Type*}
  {c : Γ → T} [ThePrime p] [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup T']
  [Module R' T'] [Module ℤ_[p] T'] [IsScalarTower ℤ_[p] R' T'] [OverGp Γ p]
  {ρ : Representation R Γ T} {σ : Representation R' Γ T'}

/-- If T is free over Z_p, every c in `crysCocycles ρ` is a cocycle: c(gh) = c(g) + g·c(h) for all
g, h. -/
lemma apply_mul [Free ℤ_[p] T] (hc : c ∈ crysCocycles ρ) :
    ∀ g h : Γ, c (g * h) = c g + ρ g (c h) := by
  intro g h
  obtain ⟨y, hy⟩ :
      ∃ y : Bmax ⊗[ℤ_[p]] T, ∀ g : Γ, 1 ⊗ₜ c g = tensorAction Bmax (toGp g) (ρ g) y - y := hc
  -- `x ↦ 1 ⊗ x` is injective, so it suffices to check the identity in `Bmax ⊗ T`, where it reads
  -- `g h y - y = (g y - y) + g (h y - y)`.
  refine Flat.tensorProduct_mk_injective ℤ_[p] _ Bmax ?_
  calc (1 : Bmax) ⊗ₜ[ℤ_[p]] c (g * h)
      = tensorAction Bmax (toGp (g * h)) (ρ (g * h)) y - y := hy (g * h)
    _ = (tensorAction Bmax (toGp g) (ρ g) y - y) +
          tensorAction Bmax (toGp g) (ρ g) (tensorAction Bmax (toGp h) (ρ h) y - y) := by
        rw [map_sub, tensorAction_tensorAction, ← map_mul, ← map_mul]
        abel
    _ = 1 ⊗ₜ c g + tensorAction Bmax (toGp g) (ρ g) (1 ⊗ₜ c h) := by rw [hy g, hy h]
    _ = 1 ⊗ₜ (c g + ρ g (c h)) := by simp [tensorAction, tmul_add]

end New.Period.crysCocycles

namespace New.Period

/-!
## Hodge bases and cocycle extensions of potentially crystalline representations

* `New.Period.IsPotentiallyCrystalline.exists_hodge_basis`: a basis of B_dR ⊗ T adapted to the Hodge
  filtration in which the action of Γ is coordinatewise.
* `New.Period.extensionRep`, `New.Period.isAdmissible_extensionRep`,
  `New.Period.jump_extensionRep_le`: the extension of a trivial module by T given by crystalline
  cocycles is admissible, and its Hodge–Tate jumps u ≠ 0 are at most those of T.
* `New.Period.crysCocycles.eventually_eq_pow_smul`: a crystalline cocycle is divisible by p^m near
  1, for every m.
-/

section CocycleContinuity

variable {p : ℕ} [ThePrime p]
  {Γ R T C : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup C] [Module R C] [Module ℤ_[p] C]
  [IsScalarTower ℤ_[p] R C] [OverGp Γ p] {ρ : Representation R Γ T}

open _root_.Algebra _root_.Submodule _root_.GRHReadable.Matrix _root_.Matrix _root_.IsScalarTower _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.NonarchimedeanGroup _root_.algebraMap

open _root_.Filter _root_.Module _root_.Matrix.Module _root_.LinearMap _root_.PadicInt _root_.GRHReadable.New.Period.crysCocycles

variable (a : C →ₗ[R] crysCocycles ρ) [Free ℤ_[p] T]

/-- The representation g(y, c) = (ρ(g)y + a(c)(g), c) on T × C: the extension of the trivial
module C by T given by the crystalline cocycles a(c). Here `proj g` evaluates a map Γ → T at g. -/
@[local simp]
noncomputable def extensionRep : Representation R Γ (T × C) where
  toFun g := ((ρ g).coprod (proj g ∘ₗ (crysCocycles ρ).subtype ∘ₗ a)).prod (LinearMap.snd R T C)
  map_one' := by
    have h_one (c : C) : (a c : Γ → T) 1 = 0 := by simpa using apply_mul (a c).prop 1 1
    ext <;> simp [h_one]
  map_mul' g h := by ext <;> simp [apply_mul (a _).prop, add_comm]

end CocycleContinuity

/-!
## Crystalline cocycles modulo p^m: continuity and corestriction

In the main results of this section, `𝒥.toGp` is an open embedding and `T` is potentially
crystalline.
-/

section CocycleReduction

open _root_.Module _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.New.Period.crysCocycles _root_.PadicInt _root_.LinearMap _root_.LE _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Topology
variable {p : ℕ} [ThePrime p]
  {Γ R T μ : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup μ] [𝒥 : OverGp Γ p]
  {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] (hj : IsOpenEmbedding 𝒥.toGp)

variable (T) in
/-- For a natural number m, the additive subgroup p^m T of T, the image of multiplication by p^m. -/
abbrev pPowMultiples (m : ℕ) : AddSubgroup T := (lsmul ℤ_[p] T (p ^ m)).range.toAddSubgroup

/-- If T is free of rank d over ℤ_p, the subgroup p^m T has index p^(md). -/
@[simp]
lemma index_pPowMultiples (m : ℕ) : (pPowMultiples T m).index = (p ^ m) ^ finrank ℤ_[p] T := by
  -- `T / p ^ m T` is the base change of `T` to `ℤ_[p] / p ^ m`, a ring with `p ^ m` elements.
  have h_card_quot : Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}) = p ^ m := by
    rw [← ker_toZModPow,
      card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _)).toEquiv]
    simp
  rw [index_eq_card]
  -- `erw` is needed because the quotient by `pPowMultiples T m` is `QuotSMulTop` only after
  -- unfolding.
  erw [pPowMultiples, range_eq_map, card_congr (QuotSMulTop.equivQuotTensor ..).toEquiv,
    card_congr ((finBasis ..).baseChange _).equivFun.toEquiv, card_pi]
  simp [h_card_quot]

end CocycleReduction

end New.Period

/-!
## Bloch–Kato cocycles: rank, finiteness and vanishing

The rank comes from the fundamental exact sequence of p-adic periods.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.CrystallineDuality
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Lift.GalLattice end GRHReadable.New.Lift.GalLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsWeilPair end GRHReadable.New.Period.IsWeilPair
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Classes of Galois lattices, pairings and local duality for crystalline cocycles

The file studies classes of Galois lattices given by admissibility, allowed Hodge–Tate jumps and
polynomials that kill inertia. It shows how a class changes under twisted duals, tensor products and
jointly injective maps. It also defines pairings `Y × L → ℤ/p^m(1)` and the extensions of `O` by
`(Y ⊗ L)^∨(1)` that they give. At `ℓ`, it proves local duality statements for potentially
crystalline lattices: a perfect `ℤ_[ℓ]`-pairing of a lattice with its dual, the sizes of the
crystalline cocycles modulo `ℓ ^ m` and a divisibility of indices. Here Z_f denotes the crystalline
cocycles `New.Period.crysCocycles`.

## Main definitions and results

* `New.Lift.InClass`: the class of lattices given by admissibility, allowed jumps and polynomials
  that kill inertia.
* `New.Lift.Pairing`: an `O(1)`-valued form on `Y ⊗ L` whose coboundary is `p ^ m` times a
  crystalline cocycle.
* `New.Lift.cupOrthogonal`: the functions `Γ → L` whose cup products with crystalline cocycles of
  the lattices of a class are coboundaries.
* `New.Lift.dualDefect`: the length of the crystalline cocycles of `L` modulo those in
  `New.Lift.cupOrthogonal`.
* `New.Period.IsPotentiallyCrystalline.index_mul_index_dual`: the sizes of Z_f(L) and Z_f(L') modulo
  `ℓ ^ m`.
* `New.Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal`: a divisibility of indices from
  local Tate duality, which bounds the cocycles of `L / ℓ ^ m` orthogonal to a subgroup of Z_f(L').

Notions from other files, for a representation `ρ` of `Γ` on an `O`-module `T`:
* `New.Period.IsAdmissible ρ F`: the elements of `Bmax ⊗ T` fixed by `F`-almost all `g` span
  `Bmax ⊗ T` over `Bmax`; `New.Period.nearOne Γ` is the pull-back to `Γ` of the neighbourhoods of
  `1` in `G_p`.
* `New.Period.IsPotentiallyCrystalline ρ`: `ρ` is admissible along `New.Period.nearOne Γ`.
* `New.Period.IsKilledBy ρ s m Q`: `ρ` is potentially crystalline and `Q` evaluated at the linear
  Frobenius `New.Period.linearFrob ρ s m` is zero.
* `New.Period.IsWeilPair s 0`: `s` lies in the inertia group of `G_p`.
* `New.Period.jump ρ γ u`: the multiplicity of the Hodge–Tate jump `u : ℤ` of `ρ` at the
  `ℤ_[p]`-algebra map `γ : O → ℂ_[p]`. It is the dimension over Q̄_p (zero if infinite) of the space
  of `γ`-semilinear maps f : T → ℂ_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.
* `New.Period.HasJumps ρ γ J`: for every integer `u`, the multiplicity `jump ρ γ u` equals the
  number of times `u` occurs in the multiset `J`.

## Relation to the literature

Known result: Local Tate duality in degree 1 as an upper bound for orthogonal cocycle groups. Only
an inequality is proved. The bound is proved by Kummer theory and dévissage when `Γ` acts by
elements of `ℓ`-power order. For a general finite module `M`,
`New.DiscreteModule.local_duality_card_dvd` gives only a divisibility, by descent from an open
subgroup `U` of index prime to `#M`. It takes as a hypothesis a largest orthogonal pair of cocycle
groups over `U`, and this file supplies that pair for the reductions of crystalline cocycles
(`h_orth`, `h_max` in `card_pairingAnnihilator_mul_card_dvd`). Perfectness of the duality and the
Euler characteristic formula are outside the scope of this file, and no result in it uses them.
Source: J.-P. Serre, Galois Cohomology (1997), II §5.2 Thm 2 and §5.7; J. S. Milne, Arithmetic
Duality Theorems (2nd ed. 2006), I 2.3, 2.8.

See also `Lib.PadicHodge.Crystalline.Regularity` and `Lib.PadicHodge.ArtinSchreierSequence`.
-/

noncomputable section

/-!
## Classes of Galois lattices under duals and tensor products; pairings

The group `Γ` acts on periods through the map `toGp : Γ → G_p` given by `[OverGp Γ p]`. The results
on twisted duals, tensor products and jointly injective maps assume that `O` is a domain, finite
over `ℤ_[p]`.
-/

namespace New.Lift

section

variable {p : ℕ} [ThePrime p] (O Γ : Type) [CommRing O] [Algebra ℤ_[p] O] [Group Γ]

/-- A finite free O-module, with compatible Z_p-module structure, together with an O-linear
representation of the group Γ on it. -/
structure GalLattice where
  /-- The underlying module `Λ`. -/
  (Carrier : Type)
  /-- `Λ` is an abelian group. -/
  [addCommGroup : AddCommGroup Carrier]
  /-- `Λ` is an `O`-module. -/
  [moduleO : Module O Carrier]
  /-- `Λ` is a `ℤ_p`-module. -/
  [moduleZp : Module ℤ_[p] Carrier]
  /-- The two module structures are compatible. -/
  [isScalarTower : IsScalarTower ℤ_[p] O Carrier]
  /-- `Λ` is free over `O`. -/
  [free : Module.Free O Carrier]
  /-- `Λ` is finitely generated over `O`. -/
  [module_finite : Module.Finite O Carrier]
  /-- The `O`-linear action of `Γ` on `Λ`. -/
  ρ : Representation O Γ Carrier

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

attribute [instance] GalLattice.addCommGroup moduleO moduleZp GalLattice.isScalarTower free
  module_finite

/-- A lattice is read as its underlying type. -/
instance instCoeSortGalLatticeType : CoeSort (GalLattice O Γ) Type := ⟨Carrier⟩

variable {O Γ} [OverGp Γ p]
  (F : Filter Γ) (K : Γ → O[X] → Prop) (U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ) (Y L : GalLattice O Γ)

/-- The lattice `Y` lies in the class given by a filter `F` on `Γ`, a relation `K`, and finite sets
`U g` of integers for the `ℤ_[p]`-algebra maps `g : O → ℂ_[p]`. The periods of `Y` fixed by almost
all elements of `Γ` for the supremum of `F` and the filter 'near 1' span
(`New.Period.IsAdmissible`); every Hodge–Tate jump of `Y` at `g` lies in `U g`; and if `K s Q` holds
and `toGp s` is in inertia, the polynomial `Q` over `O` kills `s` on the periods of `Y`
(`New.Period.IsKilledBy`). For `K = ⊥` the last condition is empty. -/
def InClass : Prop :=
  IsAdmissible Y.ρ (nearOne Γ ⊔ F) ∧
  (∀ (g : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ), jump Y.ρ g u ≠ 0 → u ∈ U g) ∧
  ∀ (s : Γ) (Q : O[X]), K s Q → IsWeilPair (toGp s) 0 → IsKilledBy Y.ρ s 0 Q

end

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

end New.Lift

/-!
## Perfect pairings and local duality for crystalline cocycles

`R` is the integer ring of a finite extension of `ℚ_ℓ`, and `Γ` maps by `𝒥.toGp` with open image to
the absolute Galois group of `ℚ_ℓ`. `L` and `L'` are potentially crystalline lattices. `b`
identifies `L'` equivariantly with the `ℤ_[ℓ]`-dual of `L`, twisted by the cyclotomic character `χ`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorMeasures
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Heisenberg elements, measures of the floors, hyperbolic bases and Plancherel at a place

Algebra and measure theory on the unitary group `G` of the form `New.Shape.Form.splitGram T`, first
over a ring with involution and a `τ` of trace one, then over a place `A` (`New.Floors.Place`),
along its floors. The basis is `e_a`, a middle block, `e*_a` (`a < ϱ`). `V_l` is spanned by the
basis vectors of floor at least `l`: for `l ≤ ϱ`, the middle block and the pairs with `l ≤ a`. `h`
is the form. The frame `f_0, …, f_ϱ` (`New.Shape.besselFrame`) is `e_0, …, e_(ϱ-1)` followed by
the last vector `z` of the middle block.

In `New.Floors.FloorGroups`, the groups `floorGroup`, `unipotentBelow`, `floorUnipotent` and
`partialUnitriangularGroup` are `G_l = U(V_l)`, `N_(<l)`, `N_l = G_l ∩ N_(<l+1)` and `Q_l`. The
group `Q_l` consists of the elements unitriangular on the first `l` frame vectors, for `l ≤ ϱ + 1`.

`∗ₘ` is convolution of measures, so `μ ∗ₘ dirac s` is the right translate of `μ` by `s`.

* `New.Floors.TraceOne.heisenbergElem`, `New.Floors.FloorGroups.exists_eq_heisenbergElem_of_mem`:
  `N_a` is a Heisenberg group, given by Eichler maps.
* `New.Floors.FloorGroups.bijOn_mulVec_eStar`: `u ↦ u e*_a` maps `N_a` bijectively onto the
  isotropic vectors `y` of `V_a` with `h(e_a, y) = 1`.
* `New.Floors.FloorGroups.existsUnique_prod_of_mem_besselU`: an element of `N_(<ϱ)` is a product in
  `N_0 ⋯ N_(ϱ-1)` with unique factors.
* `New.Floors.Place.heisenbergMeasure`, `New.Floors.ascConv`: invariant measures on `N_l` and, by
  convolution, on `N_(<j)`.
* `New.Floors.HyperbolicBasis`, `New.Floors.HyperbolicBasis.floorQuadricMeasure`: hyperbolic bases
  of `V_ϱ` and `V_b`, and measures on quadrics in `V_b`, which disintegrate the Haar measure
  (`New.Floors.HyperbolicBasis.isDisintegration_floorVolume`).
* `New.Floors.Place.plancherel_inequality`: Plancherel's inequality on `A ^ ι`.

Notions from other files:
* `New.SplitIndex`: The index set made of ϱ indices, a middle set μ, and ϱ further indices, as a
  disjoint union.
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.Floors.FloorGroups.floorOf`: The floor of a basis index: `a` for `e_a` and `e*_a`, `ϱ` for
  `z`, `ϱ + 1` for the other middle indices.
* `New.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Sum _root_.GRHReadable.Function _root_.Function _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.Filter _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.U _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {l : ℕ}

namespace FloorGroups

variable [TraceOne A] {T : 𝔰.Form A} (a : Fin 𝔰.ϱ)
  {g s : T.G} [H : IsHermitianUnit T.splitGram]
  (p q : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A)

/-! ### The Heisenberg groups of the floors and the Bessel subgroup -/

variable {a p q}

attribute [local simp ↓] _root_.GRHReadable.New.Floors.FloorGroups.heisenbergElem_mulVec
/-- If the Gram matrix of the whole space is hermitian and invertible, then the Bessel subgroup
`besselS` normalises `besselU0`, the group of the elements of `besselU` that fix the frame. -/
lemma besselS_le_normalizer_besselU0 : T.besselS ≤ Subgroup.normalizer T.besselU0 := by
  refine le_normalizer_iff.2 fun s hs u hu ↦ ?_
  obtain ⟨hu, h_frame⟩ := mem_besselU0_iff.1 hu
  refine mem_besselU0_iff.2 ⟨(besselS_le_normalizer_besselU hs u).1 hu, ?_⟩
  -- with `s⁻¹ = v * h`, the frame block ignores `h` and is multiplicative in `u` and `v`
  obtain ⟨v, hv, h, hh, hs_inv⟩ := mem_besselS.1 (inv_mem hs)
  calc
    frameMatrix (s * u * s⁻¹) = frameMatrix s * frameMatrix u * frameMatrix v := by
      rw [hs_inv, ← mul_assoc, frameMatrix_mul_besselH _ hh, frameMatrix_mul hv, frameMatrix_mul hu]
    _ = frameMatrix (s * s⁻¹) := by
      rw [h_frame, mul_one, hs_inv, ← mul_assoc, frameMatrix_mul_besselH _ hh, frameMatrix_mul hv]
    _ = 1 := by simpa using (mem_besselU0_iff.1 (one_mem T.besselU0)).2

end FloorGroups

/-! ### The Haar measure of `V_l` -/

/-! ### Hyperbolic bases, Weyl elements and changes of coordinates -/

/-! ### Convolutions along the floors, quadric measures and Plancherel -/

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The real unitary group G₁, unipotent coordinates and Bessel functions

The form `(𝔰.middleGram N).splitGram` on the space Y₀ of column vectors indexed by `𝔰.BesselIndex`
is the sum of ϱ hyperbolic planes, the identity form on X₀ = A^κ and a line of norm −N. Its
archimedean version is the complex form `New.Shape.J₁`, whose space has basis `e_a`, `x_i`, `z`,
`e*_a` with `h(z, z) = -1` for the hermitian form `h`, and frame `e_0, …, e_{ϱ-1}, z`. The file
embeds the unitary group of X₀ in U(Y₀) and in `G₁`. It gives explicit elements of the unipotent
groups 𝖴⁰ = `New.Shape.Form.besselU0` and 𝖴 = `New.Shape.Form.besselU`, and measures on them. It
then defines Bessel functions on `G₁`.

## Main definitions and results

* `New.exists_besselU_mul_toBesselH`: for N a unit, a coefficient ring with an element of trace one
  and an invertible hermitian form, every element of `besselS` is a product `u h` with `u` in
  `besselU` and `h` in the image of `New.toBesselH`.
* `New.Shape.G₁`, `New.Shape.J₁`: the group and its form.
* `New.RealPlace.unipotentOf`, `New.RealPlace.mem_besselU0_iff_unipotentOf`: a parametrization of
  the unipotent group `New.Shape.Form.besselU0` that fixes the frame.
* `New.RealPlace.embedH`: the unitary group of the `x_i` inside `G₁`.
* `New.Shape.besselHaar₀`, `New.Shape.besselHaar`: measures on 𝖴⁰ and 𝖴, pushed forward from
  Lebesgue measure on the parameters and, for 𝖴, from its product with the measure on 𝖴⁰.
* `New.IsBesselFunction`: bounded measurable functions that transform by a character under the
  unipotent group `New.Shape.Form.besselU` and by `rep` under `U(κ)`.

Notions from other files:
* `New.Shape.Form.splitGram T`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T. Identity blocks pair the first and last ϱ indices, T is the middle block, and all other
  entries are zero.
* `New.inclMatrix`: for a map u : m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `New.frameMatrix`: the square submatrix on the rows and columns of the frame.
* `New.Shape.Form.besselS`: the Bessel subgroup, generated by the unipotent group 𝖴 =
  `New.Shape.Form.besselU` and the fixer H = `New.Shape.Form.besselH` of the basis vectors that
  are not indexed by κ.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.FloorGroups`, `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure`
and `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

/-!
## The embedding of U(X₀) in U(Y₀) and its image H

The form `(𝔰.middleGram N).splitGram` on Y₀ is ϱ hyperbolic planes plus the identity form on
X₀ = A^κ plus a line of norm −N. H is the group `New.Shape.Form.besselH` of isometries that fix the
basis vectors not indexed by κ.

* `New.toBesselH`: the extension of a unitary κ × κ matrix by the identity.
-/

/-!
## The real group G₁, frame and column matrices, free-entry coordinates

Definitions for the archimedean group `New.Shape.G₁`, the unitary group of the complex form
`New.Shape.J₁`. Its basis is `e_a`, `x_i`, `z`, `e*_a`, indexed by `New.Shape.BesselIndex`, also
written `SplitIndex 𝔰.ϱ 𝔰.MiddleIndex` or `Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ`, as `inl a`,
`inr (inl (inl i))`, `inr (inl (inr ()))`, `inr (inr a)`. The frame `New.Shape.besselFrame` is
`(f_0, …, f_ϱ) = (e_0, …, e_{ϱ-1}, z)`.
-/

section RealFrame

open _root_.GRHReadable.Matrix _root_.Matrix

 namespace New

namespace RealPlace

/-! ### Upper unitriangular matrices, and properties of `J₁` -/

end RealPlace

end New

end RealFrame

/-!
## Explicit elements of 𝖴⁰, H and 𝖴 in G₁

Explicit matrices for subgroups of the unitary group `New.Shape.G₁` of the form `New.Shape.J₁`, with
basis `e_a`, `x_i`, `z`, `e*_a`.

* `New.RealPlace.liftUnitriangular`: an element of `New.Shape.Form.besselU` with a given
  unitriangular block on the frame.
-/

section UnipotentCoords

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.CStarRing _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors.FloorGroups

variable {𝔰 : Shape} {l m n o : Type} [Fintype n] [DecidableEq n]
  {e : m → n} {e' : l → n} {M : Matrix m o ℂ}

/-! ### Matrices of basis columns -/

variable [Fintype m]

/-! ### The explicit elements -/

/-! ### Membership in the subgroups -/

/-- If `s` in `G₁` fixes the frame e_0, …, e_{ϱ-1}, z (the columns of `frameCols`), then
`s * unipotentOf q = embedH h` for some `q` and some `h` in U(κ): after a correction by an element
of the frame-fixing unipotent group 𝖴⁰, `s` only acts on the span of the `x_i`. -/
theorem exists_embedH_eq_of_fix_frameCols {s : 𝔰.G₁}
    (h_fix : s.val.val * 𝔰.frameCols = 𝔰.frameCols) :
    ∃ (q : 𝔰.UnipotentParams) (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)), s * unipotentOf q = embedH h := by
  -- Correct `s` by some `unipotentOf q` to fix the dual columns as well; then it lies in
  -- `besselH`.
  obtain ⟨q, hq⟩ : ∃ q, (s * unipotentOf q).val.val * 𝔰.dualCols = 𝔰.dualCols := by
    -- The dual columns are dual to the frame, which `s` fixes, and span an isotropic space.
    refine exists_mul_unipotentOf_dualCols_eq ?_ ?_
    · rw [h_fix]
      simp [inclMatrix, ← ext_iff, Matrix.mul_apply, Matrix.one_apply, forall_fin_succ', ne_of_gt]
    · simp [inclMatrix, ← ext_iff, Matrix.mul_apply]
  suffices h_mem : s * unipotentOf q ∈ besselH from ⟨q, exists_eq_toBesselH h_mem isUnit_one⟩
  -- `s` and `unipotentOf q` both fix the frame.
  have h_frame := mem_besselFixer_of_mem_besselU0 (unipotentOf_mem_besselU0 q)
  simp_all [besselFixer, mem_floorGroup, -val_unipotentOf_coe, inclMatrix, ← ext_iff,
    Matrix.mul_apply, Matrix.one_apply, forall_fin_succ', Matrix.mul_assoc, Subgroup.mem_subgroupOf]

/-- The group 𝖴⁰ = `besselU0` of block unitriangular elements of `G₁` that fix the frame consists
exactly of the explicit isometries `unipotentOf q`. -/
theorem mem_besselU0_iff_unipotentOf {u : 𝔰.G₁} :
    u ∈ besselU0 ↔ ∃ q : 𝔰.UnipotentParams, u = unipotentOf q := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · -- `u⁻¹` fixes the frame, so `u⁻¹ * unipotentOf q = embedH h` for some `q` and `h`.
    have h_fix : u⁻¹.val.val * 𝔰.frameCols = 𝔰.frameCols := by
      simpa [besselFixer, -inv_mem_iff, Subgroup.mem_subgroupOf, Matrix.one_apply, inclMatrix,
        ← ext_iff, Matrix.mul_apply] using mem_besselFixer_of_mem_besselU0 (inv_mem hu)
    obtain ⟨q, h, hq⟩ := exists_embedH_eq_of_fix_frameCols h_fix
    -- This element also lies in 𝖴⁰, which forces it to be `1`.
    have h_mem : embedH h ∈ besselU0 := by
      simpa [hq] using mul_mem (inv_mem hu) (unipotentOf_mem_besselU0 q)
    exact ⟨q, inv_mul_eq_one.1 (hq.trans (embedH_eq_one_of_mem_besselU0 h_mem))⟩
  · rintro ⟨q, rfl⟩
    exact unipotentOf_mem_besselU0 q

end New.RealPlace

end UnipotentCoords

/-!
## Bessel functions on G₁ and right convolution

* `New.convolve`: the convolution of a vector-valued function with a complex function on a group.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Haar measures on the Bessel unipotent groups 𝖴⁰ ⊆ 𝖴 and σ-finiteness on G₁

Let `𝔰` be a shape and let 𝖴⁰ ⊆ 𝖴 be the Bessel unipotent subgroups (`New.Shape.Form.besselU0`,
`New.Shape.Form.besselU`) of the unitary group `𝔰.G₁`, which is `(𝔰.middleGram 1).G` (so 𝖴⁰ is
`(𝔰.middleGram 1).besselU0`). The elements of 𝖴 are block upper unitriangular for the levels of the
basis indices, and 𝖴⁰ also fixes the frame e_0, …, e_{ϱ-1}, z. The measures `New.Shape.besselHaar₀`
on 𝖴⁰ and `New.Shape.besselHaar` on 𝖴 are images of Lebesgue measure under explicit
parametrisations.

## Main definitions and results

* `New.RealPlace.injective_freeEntries_besselU0`, `New.RealPlace.injective_freeEntries_besselU`: the
  free entries (`New.RealPlace.freeEntries`: the entries at the free positions in the rows e_a, plus
  the imaginary parts at (e_a, e*_a)) are injective on 𝖴⁰ and on 𝖴.
* `New.RealPlace.measurePreserving_freeEntries_besselHaar₀`,
  `New.RealPlace.measurePreserving_freeEntries_besselHaar`: the free entries carry these measures to
  Lebesgue measure.
* `New.RealPlace.isUnimodularHaar_besselHaar₀`: `New.Shape.besselHaar₀` is a two-sided Haar measure
  (`New.RealPlace.IsUnimodularHaar`). An instance gives the same for `New.Shape.besselHaar`.
* `New.RealPlace.eichlerVectors`, `New.RealPlace.eichlerScalars`: the matrices ω and μ that describe
  an element of 𝖴⁰ as an Eichler map with matrix entries (`New.RealPlace.eichlerMatrix`).
* `New.RealPlace.homogeneousBall`: the balls ‖ω‖ ≤ ρ, ‖μ‖ ≤ ρ² in 𝖴⁰. Radii add under multiplication
  (`New.RealPlace.mul_mem_homogeneousBall`), and the volume is proportional to a power of the radius
  (`New.RealPlace.besselHaar₀_homogeneousBall`).
* `New.RealPlace.exists_tube`: there is a compact set whose slices along 𝖴⁰ have controlled measure
  (`New.RealPlace.IsTube`).

Notions from other files:
* `New.Shape.G₁`: The unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on κ, and one vector z with h(z, z) = −1.
* `New.Shape.BesselIndex`: The index set of the basis e_a; x_i (i in κ), z; e*_a, where a runs over
  `Fin ϱ`. The level is a at e_a, ϱ on the middle block and 2ϱ − a at e*_a (a counted from 0).

## Relation to the literature

No Bessel model is constructed here. This file gives coordinates and Lebesgue–Haar measure on the
unipotent radical and on its subgroup fixing the frame, balls and tubes for the latter, and the
σ-finiteness of Haar measures on the ambient unitary group. Source for the setting: H. Xue, Bessel
models for real unitary groups: the tempered case, Duke Math. J. 172 (2023) 995-1031; R.
Beuzart-Plessis, Astérisque 418 (2020).
-/

/-!
## Unimodular Haar measures on 𝖴 and 𝖴⁰, dilations and tubes

Right translations act on the free entries by volume preserving maps
(`New.RealPlace.exists_measurePreserving_freeEntries`), which gives right invariance. Conjugations
by the Bessel subgroup keep Haar measure (`New.RealPlace.measurePreserving_conj_bessel`) because
dilations (`New.RealPlace.exists_dilation`) conjugate each element of 𝖴 into one fixed ball.
`New.RealPlace.IsUnimodularHaar.of_freeEntries` combines the two for a subgroup of 𝖴 cut out by
prescribing entries.
-/

section UnipotentMeasure

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.GRHReadable.New.BesselIndex _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Fintype _root_.Complex _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Floors.FloorGroups _root_.Fin _root_.Matrix.Fin

variable {𝔰 : Shape}

/-- The measure ν on the subgroup S of G₁ is a σ-finite left Haar measure that is also right
invariant, invariant under inversion, and satisfies `New.HasCutoff` for the action of S on G₁: some
measurable weight on G₁ has integral one over each orbit. -/
class IsUnimodularHaar {S : Subgroup 𝔰.G₁} (ν : Measure S) : Prop extends ν.IsHaarMeasure,
  ν.IsMulRightInvariant, ν.IsInvInvariant, SigmaFinite ν, HasCutoff ν 𝔰.G₁

/-! ### The dilation and conjugation invariance -/

/-- Dilations. For T ≥ 1 there is a d in G₁ such that conjugation u ↦ d⁻¹ud multiplies the matrix
entry (i, j) by T^{level i − level j}, and ‖d⁻¹ud‖ ≤ 1 + r²‖u‖/T for u in the Bessel unipotent group
𝖴 (`besselU`). Here ϱ is the number of hyperbolic planes, r = `𝔰.r` the number of basis indices, and
the level is a at e_a, ϱ on the middle block and 2ϱ − a at e*_a, with a counted from 0. -/
theorem exists_dilation {T : ℝ} (hT : 1 ≤ T) :
    ∃ d : 𝔰.G₁,
      -- (a) conjugation by `d` rescales each entry by a power of `T`
      (∀ (u : 𝔰.G₁) (i j : 𝔰.BesselIndex),
        (d⁻¹ * u * d).val.val i j = T ^ (level i - level j : ℤ) * u.val.val i j) ∧
      -- (b) on `besselU`, conjugation by `d` brings the norm close to `1` when `T` is large
      ∀ u ∈ besselU, ‖(d⁻¹ * u * d).val.val‖ ≤ 1 + 𝔰.r ^ 2 * (‖u.val.val‖ / T) := by
  -- `d` is the diagonal matrix with entries `T ^ (𝔰.ϱ - level i)`.
  have hT_pos : 0 < T := by linarith
  have hT_ne : (T : ℂ) ≠ 0 := mod_cast hT_pos.ne'
  obtain ⟨d, hd⟩ : ∃ d : 𝔰.G₁,
      d.val.val = diagonal fun i : 𝔰.BesselIndex ↦ (T : ℂ) ^ (𝔰.ϱ - level i : ℤ) := by
    refine exists_U_coe_eq ?_
    -- The form pairs e_a with e*_a, and the exponents at these two indices add up to `0`.
    simp [← ext_iff, level, ← zpow_add₀ hT_ne]
    grind [zpow_zero]
  have h_conj (u : 𝔰.G₁) (i j : 𝔰.BesselIndex) :
      (d⁻¹ * u * d).val.val i j = T ^ (level i - level j : ℤ) * u.val.val i j := by
    simp [inv_diagonal, Ring.inverse, Pi.isUnit_iff, zpow_sub₀, field, hd, hT_ne]
  refine ⟨d, h_conj, fun u hu ↦ ?_⟩
  -- For `u` in `besselU` the entries of `d⁻¹ * u * d - 1` vanish unless `level i < level j`,
  -- and are then those of `u` divided by a positive power of `T`.
  have h_entry (i j : 𝔰.BesselIndex) : ‖((d⁻¹ * u * d).val.val - 1) i j‖ ≤ ‖u.val.val‖ / T := by
    rw [Matrix.sub_apply, h_conj]
    obtain hij | hij := le_or_gt (level j) (level i)
    · rw [mem_besselU.1 hu i j hij]
      by_cases h_eq : i = j <;> simp [h_eq, div_nonneg, hT_pos.le]
    · suffices T ^ (level i - level j : ℤ) * ‖u.val.val i j‖ ≤ ‖u.val.val‖ / T by
        simpa [ne_of_apply_ne level hij.ne, abs_of_pos hT_pos]
      grw [norm_apply_le_l2_opNorm, show (level i - level j : ℤ) ≤ -1 by lia]
      simp [field]
  calc ‖(d⁻¹ * u * d).val.val‖
      ≤ ‖(1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ + ‖(d⁻¹ * u * d).val.val - 1‖ :=
        norm_le_insert' _ 1
    _ ≤ 1 + 𝔰.r ^ 2 * (‖u.val.val‖ / T) := by grw [norm_one, l2_opNorm_le_of_apply h_entry, sq]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- Let `S` be a subgroup of G₁ cut out by asking that the entries at the positions `P` be those of
`1`, and let the Bessel subgroup `New.Shape.Form.besselS` normalise `S`; each of its elements is an
element of 𝖴 times an element `toBesselH w`. Conjugation by an element `s` of the Bessel subgroup
preserves every Haar measure of `S`. -/
lemma measurePreserving_conj_bessel {S : Subgroup 𝔰.G₁} {P : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    (hS : ∀ {u : 𝔰.G₁}, u ∈ S ↔
      ∀ i j : 𝔰.BesselIndex, P i j → u.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i j)
    {μ : Measure S} {s : (𝔰.middleGram (1 : ℂ)).G} [IsHaarMeasure μ]
    (h_norm : besselS ≤ normalizer S) (hs : s ∈ besselS) :
    MeasurePreserving (fun u : S ↦ ⟨s * u.val * s⁻¹, (h_norm hs u).mp u.2⟩) μ μ := by
  -- Let `χ t` be the factor by which conjugation by `t` scales `μ`. The supremum `b` of
  -- `χ t * μ (ball 2)` over `besselS` is positive and finite, and `χ s * b = b`; so `χ s = 1`.
  have h_closed : IsClosed (S : Set 𝔰.G₁) := isClosed_of_entries_eq_one hS
  let conj (t : normalizer (S : Set 𝔰.G₁)) : S ≃ₜ* S := by
    use S.normalizerMonoidHom t <;> exact .subtype_mk (by fun_prop) _
  let χ : normalizer (S : Set 𝔰.G₁) →* NNRealˣ :=
    .mk' (fun t ↦ Units.mk0 _ (mulEquivHaarChar_pos (conj t)).ne') fun t t' ↦ by
      -- `conj (t * t')` is by definition the composite of `conj t'` and `conj t`.
      rw [mul_comm (Units.mk0 ..)]
      simp [Units.ext_iff, ← mulEquivHaarChar_trans, conj]
      rfl
  let ball (r : ℝ) : Set S := {y | ‖y.val.val.val‖ ≤ r}
  let C : ℝ := 1 + 𝔰.r ^ 2
  have h_bound (t : besselS) : χ (inclusion h_norm t) * μ (ball 2) ≤ μ (ball (C * 2 * C)) := by
    obtain ⟨t, ht⟩ := t
    obtain ⟨u, hu, w, rfl⟩ := exists_besselU_mul_toBesselH ht isUnit_one
    -- The dilation `d` with `T = ‖u‖` rescales entries, so it normalises `S`.
    obtain ⟨d, d_entry, d_norm⟩ := exists_dilation (U.one_le_norm u)
    have hd : d ∈ normalizer (S : Set 𝔰.G₁) := by
      refine mem_normalizer_iff''.2 fun v ↦ ?_
      simp_rw [hS, d_entry, one_apply]
      congr! 3
      -- The factor is `1` on the diagonal and nonzero elsewhere.
      split <;> simp [*, zpow_ne_zero]
    -- As `χ` has commuting values, `χ (u * h) = χ (h * (d⁻¹ * u * d))`, and this last element
    -- `z` has norm at most `C`, so conjugation by it maps `ball 2` into `ball (C * 2 * C)`.
    let u' : normalizer (S : Set 𝔰.G₁) :=
      ⟨u, h_norm (mem_partialUnitriangularGroup_of_mem_besselU hu)⟩
    let h : normalizer (S : Set 𝔰.G₁) :=
      ⟨_, h_norm (mem_partialUnitriangularGroup_of_mem_floorGroup (toBesselH_mem w))⟩
    let z : normalizer (S : Set 𝔰.G₁) := h * (⟨d, hd⟩⁻¹ * u' * ⟨d, hd⟩)
    have h_scale : χ (u' * h) = χ z := by simp [z, mul_comm (χ u'), mul_assoc]
    have hz : ‖z.val.val.val‖ ≤ C := (norm_embedH_mul _).trans_le <|
      (d_norm u hu).trans (by grw [div_self_le_one, mul_one])
    have h_maps : ball 2 ⊆ conj z ⁻¹' ball (C * 2 * C) := fun y hy ↦
      norm_mul_le_of_le (norm_mul_le_of_le hz hy) ((U.norm_inv _).trans_le hz)
    calc χ (u' * h) * μ (ball 2)
        ≤ χ z * μ (conj z ⁻¹' ball (C * 2 * C)) := by grw [h_scale, h_maps]
      _ = μ (ball (C * 2 * C)) := mulEquivHaarChar_smul_preimage ..
  let b : ℝ≥0∞ := ⨆ t : besselS, χ (inclusion h_norm t) * μ (ball 2)
  have hb_pos : b ≠ 0 := by simpa [b] using measure_sublevel_ne_zero μ (by simp)
  have hb_fin : b ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_U_norm_le _).preimage_val.measure_ne_top (iSup_le h_bound)
  -- Left multiplication by `s` permutes `besselS`.
  have h_fix : χ (inclusion h_norm ⟨s, hs⟩) * b = b :=
    .trans (by simp [b, mul_iSup, mul_assoc]) (Equiv.mulLeft (⟨s, hs⟩ : besselS)).iSup_comp
  have χ_eq : mulEquivHaarChar (conj ⟨s, h_norm hs⟩) = 1 :=
    mod_cast (ENNReal.mul_eq_right hb_pos hb_fin).1 h_fix
  have h_map : μ.map (conj ⟨s, h_norm hs⟩) = μ := by
    simpa [χ_eq] using mulEquivHaarChar_smul_map μ (conj ⟨s, h_norm hs⟩)
  exact ⟨by fun_prop, h_map⟩

/-! ### Lebesgue measure in the free entries is a two-sided Haar measure -/

open scoped _root_.Classical in
/-- Let `S` be cut out by prescribing the entries at the positions `P` to be those of `1`, and let
`p` be the free positions: the pairs `(a, i)` outside `P` in a row e_a with level i < 2ϱ − a. Right
multiplication by `g` in 𝖴 acts on the coordinates `New.RealPlace.freeEntries p` of the elements of
`S` (the entries at the positions in `p` and the imaginary parts of the entries at (e_a, e*_a))
through a volume preserving map `T`. -/
theorem exists_measurePreserving_freeEntries {S : Subgroup 𝔰.G₁}
    {P : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    (hS : ∀ {u : 𝔰.G₁}, u ∈ S ↔
      ∀ i j : 𝔰.BesselIndex, P i j → u.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i j)
    {p : Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop}
    (hp : ∀ (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex), p (a, i) ↔ ¬P (.inl a) i ∧ level i < 2 * 𝔰.ϱ - a)
    {g : 𝔰.G₁} (hg : g ∈ besselU) :
    ∃ T : (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ) → (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ),
      MeasurePreserving T ∧ ∀ u ∈ S, freeEntries p (u * g) = T (freeEntries p u) := by
  -- `gCol a j ⬝ᵥ v` reads `v` as row `a` of a matrix and pairs it with column `j` of `g - 1`. The
  -- linear part `linPart` of `T` adds these to the coordinates. On the complex coordinates it is
  -- the matrix `linMatrix`, unitriangular for the levels; on the real ones it is a shear.
  let gCol (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) (x : Subtype p) : ℂ :=
    if x.val.1 = a then (g.val.val - 1) x.val.2 j else 0
  let linMatrix : Matrix (Subtype p) (Subtype p) ℂ := 1 + of fun x ↦ gCol x.val.1 x.val.2
  have h_det : linMatrix.det = 1 :=
    det_eq_one_of_unitriangular (lev := fun x ↦ -(level x.1.2 : ℤ)) fun x y hxy ↦ by
      simp [linMatrix, gCol, mem_besselU.1 hg y.val.2 x.val.2 (by lia)]
  let linPart (q : (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ)) : (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ) :=
    (linMatrix *ᵥ q.1, q.2 + fun a ↦ (gCol a (eStar a) ⬝ᵥ q.1).im)
  have h_linPart : MeasurePreserving linPart :=
    .skew_product (f := linMatrix.mulVec)
      ⟨by fun_prop, by simp [Fock.map_mulVec_addHaar_eq_smul, h_det]⟩
      (g := fun v w ↦ w + fun a ↦ (gCol a (eStar a) ⬝ᵥ v).im) (by fun_prop)
      (.of_forall fun v ↦ map_add_right_eq_self _ _)
  -- This instance is not found by search.
  have : (volume (α := (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ))).IsAddHaarMeasure :=
    prod.instIsAddHaarMeasure ..
  refine ⟨fun q ↦ linPart (q - freeEntries p 1) + freeEntries p g,
    (h_linPart.comp (measurePreserving_sub_right _ _)).add_right _ _, fun u hu ↦ ?_⟩
  have h_row (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) (hj : level j ≤ 2 * 𝔰.ϱ - a) :
      gCol a j ⬝ᵥ (freeEntries p (u - 1)).1 = ((u.val.val - 1) * (g.val.val - 1)) (.inl a) j := by
    -- A nonzero summand `i` of the matrix product lies at a position `(a, i)` in `p`.
    have h_free (i : 𝔰.BesselIndex) (hui : (u.val.val - 1) (.inl a) i ≠ 0)
        (hgi : (g.val.val - 1) i j ≠ 0) : p (a, i) := by
      have h_level : level i < level j :=
        lt_of_not_ge fun h_ge ↦ hgi (sub_eq_zero.2 (mem_besselU.1 hg i j h_ge))
      exact (hp a i).2 ⟨fun hP ↦ hui (sub_eq_zero.2 (hS.1 hu _ i hP)), h_level.trans_le hj⟩
    have h_fst {x : Subtype p} (hx : gCol a j x * (freeEntries p (u - 1)).1 x ≠ 0) :
        x.val.1 = a := of_not_not fun hne ↦ hx (by simp [gCol, hne])
    refine sum_bij_ne_zero (fun x _ _ ↦ x.val.2) (by simp) (fun x _ hx y _ hy hxy ↦ ?_)
      (fun i _ hi ↦ ?_) fun x _ hx ↦ by simp [gCol, h_fst hx, mul_comm, Matrix.one_apply]
    · exact Subtype.ext (Prod.ext ((h_fst hx).trans (h_fst hy).symm) hxy)
    · obtain ⟨hui, hgi⟩ := mul_ne_zero_iff.1 hi
      exact ⟨⟨(a, i), h_free i hui hgi⟩, mem_univ _, by simpa [gCol, mul_comm] using hi, rfl⟩
  have key : linPart (freeEntries p (u - 1)) =
      freeEntries p (u - 1) + freeEntries p ((u - 1) * (g - 1)) := by
    ext x
    · -- a complex coordinate, at a position in `p`
      have hx_level : level x.val.2 ≤ 2 * 𝔰.ϱ - x.val.1 := ((hp ..).1 x.property).2.le
      simp [linPart, linMatrix, add_mulVec, ← h_row _ _ hx_level, -map_sub]
      -- An entry of `M *ᵥ v` is by definition the dot product of a row of `M` with `v`.
      rfl
    · -- a real coordinate, at a position `(a, e*_a)`
      simp [linPart, ← h_row x (eStar x) le_rfl, -map_sub]
  simp only [← map_sub, key, ← map_add]
  congr 1
  noncomm_ring

open scoped _root_.Classical in
/-- Let S ≤ 𝖴 be a subgroup of G₁ that is normalised by the Bessel subgroup and is cut out by
prescribing the entries at the positions P to be those of the identity matrix. Give each basis index
a level: i for e_i, ϱ on the middle block, and 2ϱ − i for e*_i. Let p consist of the positions (a,
i) of row e_a that are not in P and have level i < 2ϱ − a. If the coordinates
`New.RealPlace.freeEntries p` are injective on S and carry ν to Lebesgue measure, then ν is a
σ-finite left Haar measure on S that is also right invariant and inversion invariant, and some
measurable weight on G₁ has integral one over each S-orbit (`New.RealPlace.IsUnimodularHaar`). -/
theorem IsUnimodularHaar.of_freeEntries {S : Subgroup 𝔰.G₁}
    {P : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    (hS : ∀ {u : 𝔰.G₁}, u ∈ S ↔
      ∀ i j : 𝔰.BesselIndex, P i j → u.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i j)
    {p : Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop}
    (hp : ∀ (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex), p (a, i) ↔ ¬P (.inl a) i ∧ level i < 2 * 𝔰.ϱ - a)
    (h_norm : besselS ≤ normalizer S.carrier) (h_le : S ≤ besselU) {ν : Measure S}
    (h_inj : Injective fun u : S ↦ freeEntries p u)
    (hν : MeasurePreserving (fun u : S ↦ freeEntries p u) ν) :
    IsUnimodularHaar ν := by
  have h_closed : IsClosed (S : Set 𝔰.G₁) := isClosed_of_entries_eq_one hS
  have := h_closed.polishSpace
  -- Conjugation by `g⁻¹` keeps the left Haar measure, so it is right invariant too.
  have h_haar_right : (haar : Measure S).IsMulRightInvariant := ⟨fun ⟨g, hg⟩ ↦ by
    have h_conj := measurePreserving_conj_bessel (μ := (haar : Measure S)) hS h_norm
      (mem_partialUnitriangularGroup_of_mem_besselU (h_le (inv_mem hg)))
    -- `x * g` is `g` times the conjugate `g⁻¹ * x * g`.
    convert (h_conj.mul_left _ (⟨g, hg⟩ : S)).map_eq using 2
    exact funext fun x ↦ Subtype.ext (by simp [mul_assoc])⟩
  -- Right translation acts on the coordinates by a volume preserving map.
  have h_right : ν.IsMulRightInvariant := ⟨fun g ↦ by
    obtain ⟨T, hT, hT_act⟩ := exists_measurePreserving_freeEntries hS hp (h_le g.property)
    refine (hν.measurable.measurableEmbedding h_inj).map_injective ?_
    simpa [map_map hν.measurable, measurable_mul_const, hν.map_eq, comp_def, hT_act] using
      (hT.comp hν).map_eq⟩
  have := hν.sigmaFinite
  obtain ⟨c, rfl⟩ : ∃ c : ℝ≥0∞, ν = c • haar := exists_eq_smul_haar haar h_right
  -- A Gaussian in the coordinates has integral `1`, so `c` is neither `0` nor `∞`.
  have : (volume (α := (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ))).IsAddHaarMeasure :=
    prod.instIsAddHaarMeasure ..
  have hc : c ≠ 0 ∧ c ≠ ∞ := by
    have h_int := (hν.lintegral_comp (by fun_prop)).trans
      (lintegral_gaussian_eq_one (V := (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ)))
    rw [lintegral_smul_measure, smul_eq_mul] at h_int
    exact isUnit_iff.1 (.of_mul_eq_one _ h_int)
  have := IsHaarMeasure.smul (G := S) haar hc.1 hc.2
  exact { hasCutoff_of_proper with }

/-- The free positions of 𝖴 in row e_a are the columns of level strictly between a and 2ϱ − a. -/
lemma isFreeEntry_iff_level (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex) :
    IsFreeEntry (a, i) ↔ ¬level i ≤ level (.inl a : 𝔰.BesselIndex) ∧ level i < 2 * 𝔰.ϱ - a := by
  -- By cases on the column: e_b, x_k, z or e*_b, the condition is an inequality of levels.
  obtain b | (k | _) | b := i <;> simp [IsFreeEntry, level] <;> lia

/-- The free positions of 𝖴⁰ in row e_a are the columns outside the frame e_0, …, e_{ϱ-1}, z of
level strictly between a and 2ϱ − a. -/
lemma isFreeEntry₀_iff_level (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex) :
    IsFreeEntry₀ (a, i) ↔
      ¬(level i ≤ level (Sum.inl a : 𝔰.BesselIndex) ∨ i ∈ Set.range 𝔰.besselFrame) ∧
        level i < 2 * 𝔰.ϱ - a := by
  -- By cases on the column: e_b, x_k, z or e*_b, the condition is an inequality of levels.
  obtain b | (k | _) | b := i <;> simp [level, exists_fin_succ'] <;> lia

open scoped _root_.Classical in
/-- A sum over the free positions of 𝖴⁰. Let `w` be a function of the positions (row e_a, column i)
and `y` a square array such that `w` at (e_a, e*_b) is `y b a + y a b` for `a < b`. The sum of `w`
over the free positions and of `y` over the diagonal is the sum of `w` over the columns x_i (i in κ)
and of all entries of `y`. -/
lemma sum_isFreeEntry₀_add_sum_diag (w : Fin 𝔰.ϱ × 𝔰.BesselIndex → ℝ) (y : Fin 𝔰.ϱ → Fin 𝔰.ϱ → ℝ)
    (h_pair : ∀ a b : Fin 𝔰.ϱ, a < b → w (a, eStar b) = y b a + y a b) :
    ∑ x : Subtype IsFreeEntry₀, w x.val + ∑ a : Fin 𝔰.ϱ, y a a =
      ∑ a : Fin 𝔰.ϱ, ∑ i : 𝔰.κ, w (a, 𝔰.indexX₀ i) + ∑ a : Fin 𝔰.ϱ, ∑ b : Fin 𝔰.ϱ, y b a := by
  have h_split : ∑ x : Subtype IsFreeEntry₀, w x.val =
      ∑ a, ∑ i, w (a, 𝔰.indexX₀ i) + ∑ a, ∑ b ∈ Ioi a, (y b a + y a b) := by
    simp +contextual [← subtype_univ, sum_filter, sum_prod_type, ← filter_lt_eq_Ioi, h_pair,
      ite_add_zero, sum_add_distrib]
  -- The pairs `a < b` give the entries of `y` off the diagonal.
  rw [h_split, sum_sum_Ioi_add_eq_sum_sum_off_diag, add_assoc]
  simp [compl_eq_univ_sdiff]

open scoped _root_.Classical in
/-- For q = (a, b) in `𝔰.UnipotentParams`, with a a complex ϱ×κ matrix and b a real ϱ×ϱ matrix, take
the matrix X(aWᴴ + (sk b)Dᴴ) from the linear part of `New.RealPlace.unipotentOf`. Here X, W, D have
columns e_i, x_i, e*_i, and sk is `New.skewOfReal`, the skew-hermitian matrix with real coordinates
b. Its coordinates `New.RealPlace.freeEntries` at the free entries of 𝖴⁰ (`IsFreeEntry₀`: row e_a
with column x_i or e*_b for a < b, plus the imaginary parts at (e_a, e*_a)) are given by a volume
preserving ℝ-linear isomorphism `E` from `𝔰.UnipotentParams` onto
`(Subtype IsFreeEntry₀ → ℂ) × (Fin 𝔰.ϱ → ℝ)`. -/
lemma exists_measurePreserving_linearEquiv_freeEntries :
    ∃ E : 𝔰.UnipotentParams ≃ₗ[ℝ] (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ),
      MeasurePreserving E ∧
      ∀ q : 𝔰.UnipotentParams, E q = freeEntries IsFreeEntry₀
        (𝔰.isotropicCols * (q.1 * 𝔰.definiteColsᴴ + skewOfReal q.2 * 𝔰.dualColsᴴ)) := by
  -- The map keeps the sum of squares of the coordinates, and the dimensions agree.
  let rows : 𝔰.UnipotentParams →ₗ[ℝ] Matrix (Fin 𝔰.ϱ) 𝔰.BesselIndex ℂ :=
    (mulRightLinearMap _ ℝ 𝔰.definiteColsᴴ).coprod (mulRightLinearMap _ ℝ 𝔰.dualColsᴴ ∘ₗ skewOfReal)
  let E₀ : 𝔰.UnipotentParams →ₗ[ℝ] (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ) :=
    (freeEntries IsFreeEntry₀).toLinearMap ∘ₗ mulLeftLinearMap _ ℝ 𝔰.isotropicCols ∘ₗ rows
  have h_definite (q : 𝔰.UnipotentParams) (a : Fin 𝔰.ϱ) (i : 𝔰.κ) :
      rows q a (𝔰.indexX₀ i) = q.1 a i := by simp [rows, mul_apply, inclMatrix, Matrix.one_apply]
  have h_dual (q : 𝔰.UnipotentParams) (a b : Fin 𝔰.ϱ) :
      rows q a (eStar b) = skewOfReal q.2 a b := by
    simp [rows, mul_apply, inclMatrix, Matrix.one_apply]
  have hE₀ (q : 𝔰.UnipotentParams) : E₀ q = (fun x ↦ rows q x.1.1 x.1.2, fun a ↦ q.2 a a) := by
    simp [E₀, mul_apply, h_dual, skewOfReal, inclMatrix, Prod.ext_iff, funext_iff, Matrix.one_apply]
  have h_isometry (q : 𝔰.UnipotentParams) : ∑ x, ‖(E₀ q).1 x‖ ^ 2 + ∑ a, (E₀ q).2 a ^ 2 =
      ∑ a, ∑ i, ‖q.1 a i‖ ^ 2 + ∑ a, ∑ b, q.2 a b ^ 2 := by
    -- `skewOfReal` turns the real entries `(a, b)`, `(b, a)` into one complex entry with the same
    -- sum of squares.
    have h_pair (a b : Fin 𝔰.ϱ) (hab : a < b) :
        ‖rows q a (eStar b)‖ ^ 2 = q.2 a b ^ 2 + q.2 b a ^ 2 := by
      suffices ((q.2 a b - q.2 b a) ^ 2 + (q.2 a b + q.2 b a) ^ 2) / 2 =
          q.2 a b ^ 2 + q.2 b a ^ 2 by
        simpa [h_dual, skewOfReal, hab.ne, div_pow, RCLike.norm_sq_eq_def, ← sq]
      ring
    simpa only [hE₀, h_definite] using sum_isFreeEntry₀_add_sum_diag
      (fun x ↦ ‖rows q x.1 x.2‖ ^ 2) (fun a b ↦ q.2 b a ^ 2) h_pair
  have h_inj : Injective E₀ := (injective_iff_map_eq_zero E₀).2 fun q hq ↦ by
    have h_zero : ∑ a, ∑ i, ‖q.1 a i‖ ^ 2 + ∑ a, ∑ b, q.2 a b ^ 2 = 0 := by simp [← h_isometry, hq]
    rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at h_zero
    simpa [Finset.sum_eq_zero_iff_of_nonneg, Finset.sum_nonneg, sq_nonneg, ← Matrix.ext_iff,
      Prod.ext_iff] using h_zero
  -- Each complex coordinate counts twice in the dimension.
  have h_dim : Module.finrank ℝ 𝔰.UnipotentParams =
      Module.finrank ℝ ((Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ)) := by
    rify
    simpa [Module.finrank_matrix, mul_assoc, Module.finrank_pi_fintype] using
      (sum_isFreeEntry₀_add_sum_diag (𝔰 := 𝔰) (fun _ ↦ 2) (fun _ _ ↦ 1)
        fun _ _ _ ↦ one_add_one_eq_two.symm).symm
  have : (volume (α := (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ))).IsAddHaarMeasure :=
    prod.instIsAddHaarMeasure ..
  have : (volume (α := 𝔰.UnipotentParams)).IsAddHaarMeasure := prod.instIsAddHaarMeasure ..
  exact ⟨E₀.linearEquivOfInjective h_inj h_dim, HasGaussianIntegral.measurePreserving _ h_isometry,
    fun q ↦ rfl⟩

open scoped _root_.Classical in
/-- The parametrisation `New.RealPlace.unipotentOf` sends q = (a, b), with a a complex ϱ×κ matrix
and b a real ϱ×ϱ matrix, to an element of the frame-fixing unipotent group 𝖴⁰. Read it in the free
entries of 𝖴⁰ (`New.RealPlace.freeEntries` at `New.RealPlace.IsFreeEntry₀`): the complex entries in
row e_a and column x_i (i ∈ κ) or e*_b with a < b, together with the imaginary parts at (e_a, e*_a).
In these coordinates it is a shear (a, b) ↦ (a, b + c(a)) with c continuous, followed by a volume
preserving linear isomorphism E. -/
lemma exists_freeEntries_unipotentOf_eq_shear :
    ∃ (E : 𝔰.UnipotentParams ≃ₗ[ℝ] (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ))
      (c : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ → Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ),
      MeasurePreserving E ∧ Continuous c ∧
      ∀ q : 𝔰.UnipotentParams,
        freeEntries IsFreeEntry₀ (unipotentOf q : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) =
          E (q.1, q.2 + c q.1) := by
  -- `E (a, b)` consists of the free entries of the linear part `X(aWᴴ + (sk b)Dᴴ)`.
  obtain ⟨E, hE, hE_apply⟩ := exists_measurePreserving_linearEquiv_freeEntries (𝔰 := 𝔰)
  -- The quadratic term of `unipotentOf (a, b)` only shifts `b`, by the amount `(shift a).2`.
  let shift (a : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) : 𝔰.UnipotentParams :=
    E.symm.toLinearMap (freeEntries IsFreeEntry₀ (unipotentOf (a, 0)).val.val)
  refine ⟨E, fun a ↦ (shift a).2, hE,
    (E.symm.toLinearMap.continuous_of_finiteDimensional.comp (by fun_prop)).snd, fun q ↦ ?_⟩
  have h_shift : E (shift q.1) = freeEntries IsFreeEntry₀ (unipotentOf (q.1, 0)).val.val :=
    E.apply_symm_apply _
  -- The entries in the columns x_i show that `shift` keeps the first parameter.
  have h_fst : (shift q.1).1 = q.1 := by
    ext a i
    have h_entry : (E (shift q.1)).1 ⟨(a, 𝔰.indexX₀ i), by simp⟩ =
        (unipotentOf (q.1, 0)).val.val (.inl a) (𝔰.indexX₀ i) :=
      congrFun (congrArg Prod.fst h_shift) _
    simpa [hE_apply, unipotentOf, mul_apply, inclMatrix, Matrix.one_apply] using h_entry
  -- The free entries of `unipotentOf q` are affine in `q.2`, with linear part `b ↦ E (0, b)`.
  have h_affine : freeEntries IsFreeEntry₀ (unipotentOf q).val.val =
      freeEntries IsFreeEntry₀ (unipotentOf (q.1, 0)).val.val + E (0, q.2) := by
    have h_matrix : (unipotentOf q).val.val = (unipotentOf (q.1, 0)).val.val +
        𝔰.isotropicCols * (skewOfReal q.2 * 𝔰.dualColsᴴ) := by
      simp [unipotentOf, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, sub_eq_neg_add,
        add_assoc]
    rw [h_matrix, map_add, hE_apply, Matrix.zero_mul, zero_add]
  rw [h_affine, ← h_shift, ← map_add]
  exact congrArg E (Prod.ext (by simp [h_fst]) (add_comm _ _))

/-- The free-entry coordinates (`New.RealPlace.freeEntries` at `New.RealPlace.IsFreeEntry₀`: the
entries in row e_a and column x_i or e*_b with b > a, together with the imaginary parts at
(e_a, e*_a)) are injective on the unipotent group 𝖴⁰ (`New.Shape.Form.besselU0`) of G₁. -/
theorem injective_freeEntries_besselU0 :
    Injective fun u : (𝔰.middleGram (1 : ℂ)).besselU0 ↦
      freeEntries IsFreeEntry₀ (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) := by
  classical
  obtain ⟨E, c, -, -, h_coord⟩ := exists_freeEntries_unipotentOf_eq_shear (𝔰 := 𝔰)
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  -- Every element of 𝖴⁰ is some `unipotentOf q`, and `E` and the shear are injective.
  obtain ⟨p, rfl⟩ := mem_besselU0_iff_unipotentOf.1 hu
  obtain ⟨q, rfl⟩ := mem_besselU0_iff_unipotentOf.1 hv
  have h_image : E (p.1, p.2 + c p.1) = E (q.1, q.2 + c q.1) := by simpa only [h_coord] using huv
  obtain ⟨h_fst, h_snd⟩ := Prod.mk.inj (E.injective h_image)
  obtain rfl : p = q := Prod.ext h_fst (by simpa [h_fst] using h_snd)
  rfl

/-- Call e_a, for a < ϱ, the first ϱ basis vectors of the Bessel basis e, x_i, z, e*
(`New.Shape.BesselIndex`). The coordinates `New.RealPlace.freeEntries` at
`New.RealPlace.IsFreeEntry` are injective on the Bessel unipotent group 𝖴 (`New.Shape.Form.besselU`)
of G₁. These are the complex entries in row e_a and column e_b or e*_b with b > a, or any column
x_i, z of the middle block, together with the imaginary parts at (e_a, e*_a). -/
theorem injective_freeEntries_besselU :
    Injective fun u : (𝔰.middleGram (1 : ℂ)).besselU ↦
      freeEntries IsFreeEntry (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) := by
  intro u v huv
  classical
  -- Multiply on the right by `v⁻¹`: the element `w = u * v⁻¹` has the coordinates of `1`.
  obtain ⟨T, -, hT_act⟩ : ∃ T, MeasurePreserving T volume volume ∧ ∀ x ∈ besselU,
      freeEntries IsFreeEntry (x * (v⁻¹).val).val.val = T (freeEntries IsFreeEntry x.val.val) :=
    exists_measurePreserving_freeEntries mem_besselU isFreeEntry_iff_level v⁻¹.property
  let w : 𝔰.G₁ := u * v⁻¹
  have hw_one : freeEntries IsFreeEntry w.val.val = freeEntries IsFreeEntry 1 := by
    simpa [w, ← hT_act] using congrArg T huv
  have hw_entry {a : Fin 𝔰.ϱ} {j : 𝔰.BesselIndex} (h_free : IsFreeEntry (a, j)) :
      w.val.val (.inl a) j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (.inl a) j :=
    congrFun (congrArg Prod.fst hw_one) ⟨(a, j), h_free⟩
  -- The frame columns above the level diagonal are free entries, so `w` fixes the frame.
  have h_frame : ∀ i j : 𝔰.BesselIndex, level i < level j → j ∈ Set.range 𝔰.besselFrame →
      ∃ a : Fin 𝔰.ϱ, i = .inl a ∧ IsFreeEntry (a, j) := by
    -- An index outside the rows e_a has level at least ϱ, and the frame has level at most ϱ.
    simp [IsFreeEntry, level, exists_fin_succ']
    lia
  have hw_mem : w ∈ besselU0 := by
    refine mem_besselU0_iff_apply.2 fun i j hij ↦ ?_
    obtain h_le | h_lt := le_or_gt (level j) (level i)
    · exact mem_besselU.1 (mul_mem u.property (inv_mem v.property)) i j h_le
    · obtain ⟨a, rfl, h_free⟩ := h_frame i j h_lt (hij.resolve_left h_lt.not_ge)
      exact hw_entry h_free
  -- On 𝖴⁰ the coordinates are injective, and its free positions are among those of 𝖴.
  have h_sub : ∀ x : Fin 𝔰.ϱ × 𝔰.BesselIndex, IsFreeEntry₀ x → IsFreeEntry x := by simp
  have hw_one₀ : freeEntries IsFreeEntry₀ w.val.val = freeEntries IsFreeEntry₀ 1 :=
    Prod.ext (funext fun x ↦ hw_entry (h_sub _ x.property)) (congrArg Prod.snd hw_one :)
  -- So `w = 1`, that is `u = v`.
  have h_eq : (⟨w, hw_mem⟩ : (𝔰.middleGram (1 : ℂ)).besselU0) = 1 :=
    injective_freeEntries_besselU0 hw_one₀
  simpa [w, mul_inv_eq_one] using h_eq

/-!
### Balls in 𝖴⁰ and tubes along 𝖴⁰

Write e, x, e* for the rows of basis vectors (e_a), (x_i), (e*_a); there are ϱ = n − 1 vectors e_a
and k = |κ| vectors x_i. An element of 𝖴⁰ acts like an Eichler map with matrix entries: it is given
by a k×ϱ matrix ω and a ϱ×ϱ matrix μ with μ + μᴴ = ωᴴ ω. The inverse of (ω, μ) is (−ω, μᴴ), so the
balls are symmetric.
-/

end New.RealPlace

end UnipotentMeasure

/-! ## σ-finiteness of Haar measures on G₁ -/

section RealMeasures

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

/-- A Haar measure on `New.Shape.G₁` is σ-finite. -/
instance New.sigmaFinite_G₁ {𝔰 : Shape} {μ : Measure 𝔰.G₁} [μ.IsHaarMeasure] : SigmaFinite μ :=
  inferInstance

end RealMeasures
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.SphereFibres
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The spheres of ℂ^κ as fibres of the standard form

* `New.Floors.exists_isDisintegration_le_sphereDensity`: in rank at least two, the volume of ℂ^κ
  disintegrates along y ↦ y* y into a measurable family of measures on the spheres, whose mass on a
  box is bounded.

Notions from other files:
* `New.Floors.Place.IsDisintegration`: a family of measures, indexed by the skew scalars, whose
  integrals of compactly supported continuous functions are finite and continuous in the index and
  which integrates over the index to a given measure, the index recording the value of a form.
* `New.Floors.lintegral_eq_polar`: polar coordinates on ℂ^κ by the unitary group. The squared norm
  r has density `sphereDensity k r / 2`, where `sphereDensity k r` = 2 π^k r^(k-1) / (k-1)!.

## Relation to the literature
Elementary: polar coordinates.
-/

namespace New.Floors

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.RealPlace

/-- Substitution of `r = 2 t` in a Lebesgue integral over the real line. -/
lemma lintegral_eq_lintegral_two_mul {G : ℝ → ENNReal} (hG : Measurable G) :
    ∫⁻ r : ℝ, G r = ∫⁻ t : ℝ, 2 * G (2 * t) := by
  conv_lhs => rw [← smul_map_volume_mul_left two_ne_zero, lintegral_smul_measure,
    lintegral_map hG (by fun_prop)]
  rw [lintegral_const_mul _ (by fun_prop)]
  simp

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.TensorModel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.GL.eval_toPoly _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_toPoly _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toPoly_schur _root_.GRHReadable.New.toPoly_weylEval _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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
# The Weyl module inside the tensors of its diagram

A tensor in the product of exterior powers, one factor for each column of the diagram, is written as
a function on the column fillings `New.ColumnFilling`, which index the basis tensors.

* `New.fillingMatrix`: the integral matrix that embeds the Weyl module into tensors. Its row at a
  column filling holds the coordinates, in the standard basis, of the product of minors
  `New.fillingPoly` of that filling.
* `New.fillingMatrixOver_mul_schur`: the Schur matrix of a family of square matrices, one for each
  place `τ`, is the restriction of their action `New.minorsMatrix` on tensors.
* `New.span_fillingPoly`: the products of minors span the module of Borel semi-invariants, whose
  dual is the Weyl module.
* `New.exists_fillingMatrix_leftInverse`: the Weyl module is a direct summand of the integral
  tensors.
* `New.exists_fillingMatrix_mulVec_eq_iff_mem_span`: the Weyl module over `ℤ` consists of the
  integral tensors in the span over `ℚ` of the tensors of rational matrices.

Notions from other files:
* A `Tableau` lists the entries of each column; `tableauPoly R e T` is the product, over the columns
  of the tableau `T`, of the `minor` whose rows are the images under `e` of the entries. Here
  `minor R I` is the determinant of the variables `y` in the rows `I` and the first columns;
  `MatrixPoly ι R` is the ring of polynomials in these variables `y`, indexed by `ι × ℕ` (a row and
  a column number).
* `nablaBasis R n κ`, the standard basis, is a chosen basis of products of minors of the module
  `nablaFamily R n κ`, indexed by `WeylIndexFamily n κ`; `nablaCombination κ` takes a coordinate
  vector to its combination of this basis. A vector of the Weyl module is given by its coordinates
  `WeylIndexFamily n κ → R` in the dual basis.
* `rowSubst z` substitutes `z y` for `y`, and row `i` of `schur κ z` holds the coordinates of
  `rowSubst z` of the basis element `i`; so `schur κ z` acts on the Weyl module.

## Relation to the literature

Known result: the Weyl module over `ℤ` as a direct summand as a ℤ-module of a tensor product of
exterior powers. Source: Akin, Buchsbaum and Weyman, Schur functors and Schur complexes.
-/

noncomputable section

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New _root_.GRHReadable.New.«GL»

namespace New

section Tensors

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}

variable [Fintype Φ]

variable (κ) in
/-- The matrix by which `z` acts on tensors: the entry at `(T, T')` is the product, over the
columns of the diagram, of the minor of `z τ` with rows from `T` and columns from `T'`, where `τ`
is the place of the column. -/
def minorsMatrix (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    Matrix (ColumnFilling n κ) (ColumnFilling n κ) R :=
  of fun T T' : ColumnFilling n κ ↦ ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
    ((z τ).submatrix (fillingRows T τ h j) (fillingRows T' τ h j)).det

end Tensors

section Action

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
  [Fintype Φ]

/-- The action `minorsMatrix` of transposed matrices on tensors is the transpose of the action. -/
lemma minorsMatrix_transpose (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    minorsMatrix κ (fun τ : Φ ↦ (z τ)ᵀ) = (minorsMatrix κ z)ᵀ := by
  ext T T'
  simp only [minorsMatrix, of_apply, transpose_apply, ← transpose_submatrix, det_transpose]

variable [DecidableEq Φ]

/-- Substituting `z y` for `y` in the product of minors `fillingPoly` of a column filling `T` gives
the combination of these products with row `T` of the matrix `minorsMatrix` as coefficients. -/
lemma rowSubst_fillingPoly (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) (T : ColumnFilling n κ) :
    rowSubst z (fillingPoly R T) =
      ∑ T' : ColumnFilling n κ, minorsMatrix κ z T T' • fillingPoly R T' :=
  rowSubst_prod_tableauPoly z (fillingRows T)

end Action

section Embedding

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
  [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)]

/-- For a family `z` of square matrices, the embedding `fillingMatrixOver` of the Weyl module into
tensors intertwines the Schur matrix `schur κ z`, the action of `z` on the Weyl module, with
`minorsMatrix κ z`, the action of `z` on tensors by products of minors. -/
lemma fillingMatrixOver_mul_schur (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    fillingMatrixOver R n κ * schur κ z = minorsMatrix κ z * fillingMatrixOver R n κ := by
  refine funext fun T : ColumnFilling n κ ↦ ?_
  -- Both rows are compared as combinations of the standard basis, which is independent.
  apply nablaCombination_injective
  calc nablaCombination κ ((fillingMatrixOver R n κ * schur κ z) T)
      = rowSubst z (nablaCombination κ (fillingMatrixOver R n κ T)) := by
        simp [mul_apply_eq_vecMul, vecMul_eq_sum,
          Fintype.linearCombination_apply]
    _ = nablaCombination κ ((minorsMatrix κ z * fillingMatrixOver R n κ) T) := by
        simp [nablaCombination_fillingMatrixOver, rowSubst_fillingPoly, mul_apply_eq_vecMul,
          vecMul_eq_sum]

end Embedding

end New
end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.WeylKernel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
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

section Hook

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Finsupp _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.RingHom

namespace New

variable {Φ : Type} [Fintype Φ] {κ : Φ → ℕ → ℕ} {N : Φ → ℕ} {L : ℕ}

lemma prod_factorial_le_factorial_sum {ι : Type} (s : Finset ι) (a : ι → ℕ) :
    ∏ i ∈ s, (a i)! ≤ (∑ i ∈ s, a i)! :=
  le_of_dvd (factorial_pos _) (prod_factorial_dvd_factorial_sum s a)

/-- Two monomials with coefficients `± 1` have Fock pairing at most `d !`, where `d` is the degree
of the first. -/
lemma fockPairing_monomial_monomial_le {σ : Type} (α β : σ →₀ ℕ) (ε ε' : ℤˣ) :
    fockPairing ℤ (monomial α (ε : ℤ)) (monomial β (ε' : ℤ)) ≤ (α.degree)! := by
  classical
  have h_factorial : (α.prod fun _ a ↦ a !) ≤ (α.degree)! :=
    prod_factorial_le_factorial_sum α.support α
  have h_unit : (ε : ℤ) * ε' ≤ 1 := Int.le_of_dvd one_pos (ε.isUnit.mul ε'.isUnit).dvd
  have h_coeff : (ε : ℤ) * (monomial β (ε' : ℤ)).coeff α ≤ 1 := by grind [coeff_monomial]
  grw [fockPairing_monomial, h_coeff, mul_one, h_factorial]

/-- Take at each place `τ` a filling `T τ` with `κ τ h` columns of height `h` for `h < N τ`, and
multiply the minors of all columns. If the degree `∑ τ, ∑ h < N τ, h * κ τ h` of this product is at
most `L`, then its Fock pairing with itself is at most `L ^ (3 * L)`. -/
lemma fockPairing_tableauPoly_le {n : Φ → Type} (T : ∀ τ : Φ, Tableau (n τ) (N τ) (κ τ))
    (h_degree : ∑ τ : Φ, ∑ h ∈ range (N τ), h * κ τ h ≤ L) :
    fockPairing ℤ (∏ τ : Φ, tableauPoly ℤ (Sigma.mk τ) (T τ))
      (∏ τ : Φ, tableauPoly ℤ (Sigma.mk τ) (T τ)) ≤ (L : ℤ) ^ (3 * L) := by
  classical
  -- Expand each minor over permutations. The product becomes a sum of signed monomials of degree
  -- `d`, one for each choice `s : S` of a permutation for every column, and `card S ≤ d !`.
  let S : Type := ∀ (τ : Φ) (h : Fin (N τ)), Fin (κ τ h) → Equiv.Perm (Fin h)
  let α (s : S) : (Σ τ : Φ, n τ) × ℕ →₀ ℕ :=
    ∑ τ : Φ, ∑ h : Fin (N τ), ∑ j : Fin (κ τ h), ∑ i : Fin h, single (⟨τ, T τ h j (s τ h j i)⟩, i) 1
  let ε (s : S) : ℤˣ := ∏ τ : Φ, ∏ h : Fin (N τ), ∏ j : Fin (κ τ h), (s τ h j).sign
  let d : ℕ := ∑ τ : Φ, ∑ h : Fin (N τ), κ τ h * h
  have h_expand :
      ∏ τ : Φ, tableauPoly ℤ (Sigma.mk τ) (T τ) = ∑ s : S, monomial (α s) (ε s : ℤ) := by
    simp_rw [tableauPoly, minor, det_apply, prod_univ_sum, prod_smul, of_apply, X,
      ← monomial_sum_one, smul_monomial]
    simp [α, ε, S, Units.smul_def]
  have h_degree_eq (s : S) : (α s).degree = d := by simp [α, d]
  have h_card : Fintype.card S ≤ d ! := by
    -- the product over all columns of (height)! is at most the factorial of the sum of the heights
    let height : (Σ (τ : Φ) (h : Fin (N τ)), Fin (κ τ h)) → ℕ := fun ⟨_, h, _⟩ ↦ h
    simpa [S, d, height, Fintype.card_perm, Fintype.prod_sigma, Fintype.sum_sigma] using
      prod_factorial_le_factorial_sum univ height
  have h_d_le : d ≤ L := by simpa only [d, sum_range, mul_comm] using h_degree
  rw [h_expand]
  calc
    _ = ∑ s : S, ∑ t : S, fockPairing ℤ (monomial (α s) (ε s : ℤ)) (monomial (α t) (ε t : ℤ)) := by
      simp_rw [LinearMap.map_sum₂, map_sum]
    _ ≤ ∑ _s : S, ∑ _t : S, (d ! : ℤ) := by
      gcongr with s _ t
      grw [fockPairing_monomial_monomial_le, h_degree_eq]
    _ = Fintype.card S * (Fintype.card S * (d ! : ℤ)) := by simp
    _ ≤ (d ! : ℤ) ^ 3 := by grw [h_card, h_card, pow_three]
    _ ≤ ((L : ℤ) ^ L) ^ 3 := by grw [h_d_le, factorial_le_pow, cast_pow]
    _ = (L : ℤ) ^ (3 * L) := by rw [← pow_mul, mul_comm]

/-- Suppose the diagrams with `κ τ h` columns of height `h < N τ` have at most `L` boxes in total,
that is, Σ_τ Σ_{h<N τ} h·κ τ h ≤ L. Then `hookNumber κ N` is at most `(L ^ L) ^ 3`. Here
`hookNumber κ N` is the integer ⟨f,f⟩ = f(∂)f(0), where f is the product over places τ and heights
h < N τ of the leading principal h×h minors raised to the power κ τ h. -/
lemma hookNumber_le (h_degree : ∑ τ : Φ, ∑ h ∈ range (N τ), h * κ τ h ≤ L) :
    hookNumber κ N ≤ ((L : ℤ) ^ L) ^ 3 := by
  -- `highestPoly ℤ κ N` is the product of minors for the fillings `T` with `i` in row `i`.
  let T : ∀ τ : Φ, Tableau (Fin (N τ)) (N τ) (κ τ) := fun _ h _ ↦ Fin.castLE h.is_le'
  rw [← pow_mul, mul_comm, hookNumber, highestPoly]
  exact fockPairing_tableauPoly_le T h_degree

end New

end Hook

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

namespace New.GL

/-! ### Evaluation vectors and the kernel -/

/-- For square matrices `g τ` and scalars `s τ`, the block diagonal matrix `diag(g τ, s τ)`,
reindexed by `n' τ` through the bijection `ι τ : n τ ⊕ Unit ≃ n' τ`. -/
noncomputable def blockScalar (τ : Φ) : Matrix (n' τ) (n' τ) R :=
  ((g τ).fromBlocks 0 0 (diagonal fun _ ↦ s τ)).reindex (ι τ) (ι τ)

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
lemma rankAt_eq_succ (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ n' τ) (τ : Φ) : rankAt n' τ = rankAt n τ + 1 := by
  simp [← card_congr (ι τ)]

end New.«GL»

end Gram

/-!
## Zariski density of the unitary group and Schur's lemma

`New.weylEval n κ y` is the vector of the values at the array `y` of the basis minor products.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MatricesNearIdentity
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.discreteTopology_Gamma _root_.GRHReadable.New.Space.instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Matrices near the identity: Jacobi's formula and norm estimates

This file collects known facts on complex matrices near the identity.
It proves Jacobi's formula for the derivative of the determinant at the identity and
`det (exp M) = exp (tr M)`.
Estimates in the Hilbert–Schmidt norm, which is the norm of all matrices in this file, control the
inverse and the logarithm of `1 + X` and the exponential of `X`.
The logarithm of an element of `USign ε` near `1` lies in the Lie algebra.
A matrix at distance less than `1` from the identity is accretive.

## Main definitions and results

* `New.hasDerivAt_det_of_eq_one`: along a differentiable curve of complex matrices through the
  identity, the derivative of the determinant there is the trace of the velocity.
* `New.DiscreteSeries.logOneAdd` and `exp_logOneAdd`: the logarithm of `1 + X` for `‖X‖ ≤ 1 / 2`.

Notions from other files:
* `signMatrix ε` is the diagonal matrix with entries `ε i = ±1`, and `USign ε` is its unitary group.
* `unitaryLie J` is the space of matrices `X` with `Xᴴ * J + J * X = 0`.
* `entryMask r X` keeps the entries `(i, j)` of `X` with `r i j` and replaces the others by `0`.
* A matrix `A` is accretive (`A.IsAccretive`) if `A + Aᴴ` is positive definite.
-/

noncomputable section

/-! ## Jacobi's formula for the derivative of the determinant -/

/-!
## Matrices near the identity in the Hilbert–Schmidt norm

The main results are the bound `‖tr (X Y)‖ ≤ ‖X‖ ‖Y‖`, invariance under unitary left factors, the
inverse of `1 + X` for small `X`, the formula `det (exp M) = exp (tr M)`, and the logarithm of
`1 + X`, written as the integral of `(1 + s X)⁻¹ X` over `[0, 1]`. The logarithm of an element of
`USign ε` near `1` lies in the Lie algebra, and a matrix at distance less than `1` from the identity
is accretive.
-/

section FrobeniusNormTools

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.Frobenius _root_.Complex _root_.intervalIntegral _root_.ComplexConjugate _root_.MatrixOrder _root_.WithLp

namespace New.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {P X Y : Matrix n n ℂ} {ρ : ℝ}

/-- Jacobi's formula along `t ↦ exp (t • M)`: the derivative of `det (exp (t • M))` at `s` is
`det (exp (s • M)) * tr M`. -/
lemma hasDerivAt_det_exp_smul (M : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • M)).det)
      ((NormedSpace.exp (s • M)).det * M.trace) s := by
  have h_path : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t - s) • M)) M s := by
    -- `using!`: the two instances of the topology on matrices agree only up to defeq.
    simpa using! (hasDerivAt_exp_smul_const M (s - s)).comp_sub_const s s
  have h_split (t : ℝ) : NormedSpace.exp (t • M) =
      NormedSpace.exp (s • M) * NormedSpace.exp ((t - s) • M) := by
    simp [← Matrix.exp_add_of_commute _ _ (((Commute.refl M).smul_left s).smul_right _), ← add_smul]
  simpa only [← det_mul, ← h_split] using
    (hasDerivAt_det_of_eq_one (by simp) h_path).const_mul (NormedSpace.exp (s • M)).det

/-- The determinant of the exponential of a matrix is the exponential of its trace. -/
lemma det_exp (M : Matrix n n ℂ) : (NormedSpace.exp M).det = cexp M.trace := by
  -- The function `t ↦ det (exp (t M)) * exp (-t tr M)` has derivative zero, by Jacobi's formula,
  -- so it takes equal values at `1` and `0`.
  have h_deriv (s : ℝ) : HasDerivAt
      (fun t : ℝ ↦ (NormedSpace.exp (t • M)).det * cexp (-(t * M.trace))) 0 s := by
    have h_scalar : HasDerivAt (fun t : ℝ ↦ cexp (-(t * M.trace)))
        (cexp (-(s * M.trace)) * -M.trace) s := by
      simpa using ((ofRealCLM.hasDerivAt (x := s)).mul_const M.trace).neg.cexp
    exact ((hasDerivAt_det_exp_smul M s).fun_mul h_scalar).congr_deriv (by ring)
  simpa [Complex.exp_neg, mul_inv_eq_one₀] using
    is_const_of_deriv_eq_zero (fun s ↦ (h_deriv s).differentiableAt) (fun s ↦ (h_deriv s).deriv) 1 0

lemma det_one_add_eq_exp_trace_logOneAdd (hX : ‖X‖ ≤ 2⁻¹) :
    (1 + X).det = cexp (logOneAdd X).trace := by
  rw [← det_exp, exp_logOneAdd hX]

/-- If `1 + X` preserves the form `J`, that is `(1 + X)ᴴ * J * (1 + X) = J`, and `‖X‖ ≤ 1 / 2`, then
for `0 ≤ s ≤ 1` the integrand `G s = (1 + s • X)⁻¹ * X` of `logOneAdd X` satisfies
`(G s)ᴴ * J = -(J * G (1 - s))`. -/
lemma conjTranspose_inv_one_add_smul_mul_form {X J : Matrix n n ℂ}
    (h_form : (1 + X)ᴴ * J * (1 + X) = J) (h_norm : ‖X‖ ≤ 2⁻¹) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((1 + s • X)⁻¹ * X)ᴴ * J = -(J * ((1 + (1 - s) • X)⁻¹ * X)) := by
  set A : Matrix n n ℂ := 1 + s • X
  set A' : Matrix n n ℂ := 1 + (1 - s) • X
  have h_adj : Xᴴ * J * (1 + X) = -(J * X) := by
    rw [conjTranspose_add, conjTranspose_one] at h_form
    linear_combination (norm := noncomm_ring) h_form
  have h_inv : A * A⁻¹ = 1 := mul_nonsing_inv _ (det_one_add_smul_ne_zero h_norm hs).isUnit
  have h_inv' : A' * A'⁻¹ = 1 :=
    mul_nonsing_inv _ (det_one_add_smul_ne_zero h_norm (Set.Icc.one_sub_mem hs)).isUnit
  have h_line : Aᴴ * (J * (1 + X)) = J * A' :=
    calc Aᴴ * (J * (1 + X)) = J * (1 + X) + s • (Xᴴ * J * (1 + X)) := by
          simp [A, add_mul, mul_assoc, star_trivial]
      _ = J * A' := by
          simp [h_adj, A', mul_add J, sub_smul, mul_sub, add_sub_assoc, ← sub_eq_add_neg]
  calc (A⁻¹ * X)ᴴ * J = Xᴴ * A⁻¹ᴴ * (J * A') * A'⁻¹ := by
        simp only [conjTranspose_mul, mul_assoc, h_inv', mul_one]
    _ = Xᴴ * (A * A⁻¹)ᴴ * (J * (1 + X)) * A'⁻¹ := by
        simp only [← h_line, conjTranspose_mul, mul_assoc]
    _ = -(J * (A'⁻¹ * X)) := by
        rw [h_inv, conjTranspose_one, mul_one, ← mul_assoc, h_adj, neg_mul, mul_assoc,
          commute_inv_one_add_smul (.refl X)]

/-- Let `g` be in `USign ε`, the unitary group of the sign matrix `J = signMatrix ε`, with
Hilbert–Schmidt distance at most `1 / 2` from `1`. Then its logarithm `L = logOneAdd (g - 1)` lies
in the Lie algebra `unitaryLie J`, that is, `Lᴴ * J + J * L = 0`. -/
lemma logOneAdd_mem_unitaryLie {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (g : USign ε)
    (h_near : ‖((g : GL n ℂ) : Matrix n n ℂ) - 1‖ ≤ 2⁻¹) :
    logOneAdd (((g : GL n ℂ) : Matrix n n ℂ) - 1) ∈ unitaryLie (signMatrix ε) := by
  -- Let `J = signMatrix ε`, `X = g - 1` and `G s = (1 + s X)⁻¹ X`. From `gᴴ J g = J` we get
  -- `(G s)ᴴ J = -J G (1 - s)`; integrate over `s`.
  set X : Matrix n n ℂ := ((g : GL n ℂ) : Matrix n n ℂ) - 1
  let G (s : ℝ) : Matrix n n ℂ := (1 + s • X)⁻¹ * X
  have h_form : (1 + X)ᴴ * signMatrix ε * (1 + X) = signMatrix ε := by
    rw [add_sub_cancel]
    exact g.property
  have h_reflect (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
      (G s)ᴴ * signMatrix ε = -(signMatrix ε * G (1 - s)) :=
    conjTranspose_inv_one_add_smul_mul_form h_form h_near (by simpa using hs)
  have hG : ContinuousOn G (Set.uIcc 0 1) := continuousOn_inv_one_add_smul_mul h_near
  let adj : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (ContinuousLinearMap.mul ℝ _).flip (signMatrix ε) ∘L
    (starL' ℝ (A := Matrix n n ℂ)).toContinuousLinearMap
  have h_left : ∫ s in 0..1, (G s)ᴴ * signMatrix ε = (logOneAdd X)ᴴ * signMatrix ε :=
    adj.intervalIntegral_comp_comm hG.intervalIntegrable
  have h_right : ∫ s in 0..1, signMatrix ε * G s = signMatrix ε * logOneAdd X :=
    (ContinuousLinearMap.mul ℝ _ (signMatrix ε)).intervalIntegral_comp_comm hG.intervalIntegrable
  change (logOneAdd X)ᴴ * signMatrix ε + signMatrix ε * logOneAdd X = 0
  rw [← h_left, ← h_right, integral_congr h_reflect, integral_neg,
    integral_comp_sub_left (fun s ↦ signMatrix ε * G s)]
  simp

/-- If `X` has Hilbert–Schmidt norm at most `1 / 2`, then `logOneAdd X`, the integral of
`(1 + s • X)⁻¹ * X` over `[0, 1]`, has norm at most `2 * ‖X‖`. -/
lemma norm_logOneAdd_le (hX : ‖X‖ ≤ 2⁻¹) : ‖logOneAdd X‖ ≤ 2 * ‖X‖ := by
  have h_integrand (s : ℝ) (hs : s ∈ Set.uIoc (0 : ℝ) 1) : ‖(1 + s • X)⁻¹ * X‖ ≤ 2 * ‖X‖ := by
    have h_smul : ‖s • X‖ ≤ 2⁻¹ := norm_smul_le_of_le_one s hX (by grind)
    have h_near : ‖(1 + s • X)⁻¹ - 1‖ ≤ 1 := by linarith [norm_inv_one_add_sub_one_le h_smul]
    calc ‖(1 + s • X)⁻¹ * X‖ = ‖X + ((1 + s • X)⁻¹ - 1) * X‖ := by simp [sub_one_mul]
      _ ≤ 2 * ‖X‖ := by grw [norm_add_le, norm_mul_le, h_near, one_mul, two_mul]
  simpa [logOneAdd] using norm_integral_le_of_norm_le_const h_integrand

/-- A matrix `X` at Hilbert–Schmidt distance less than `1` from the identity is accretive, that is,
`X + Xᴴ` is positive definite. -/
lemma isAccretive_of_norm_sub_one_lt (h_near : ‖X - 1‖ < 1) : X.IsAccretive := by
  rw [Matrix.IsAccretive, ← star_eq_conjTranspose]
  exact ((StarOrderedRing.isStrictlyPositive_iff_spectrum_pos _ (.add_star_self X)).2
    fun _ hx ↦ pos_of_mem_spectrum_add_star h_near hx).posDef

end New.DiscreteSeries

end FrobeniusNormTools

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.AdelicRepresentation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The adelic Weil representation on 𝒮(V) and its theta functional

The adelic Heisenberg datum β = `New.adelicHeisenberg E s` on `𝔸 ^ n`, with vacuum function e =
`New.vacuumFn`, splits into a real and a finite part. The data of the adelic Weil representation
(measure, multiplier Δ and action of the adelic unitary group `New.G E s`) are built as products of
the real and the finite data. For a hermitian space with a point `V` (`New.Space`), the space
`New.𝒮 V`, whose vectors are also called data, is the model `Model (adelicHeisenberg E s)`. It
carries the Heisenberg operators `New.Space.ϱ` (`ρ x` or `heisenbergOp x` on the model), the Weil
representation `New.Space.ω`, the inner product `New.Space.dataInner` (`⟨·, ·⟩`, conjugate linear on
the left) and the vacuum `New.Space.vacElem`. A theta functional is a bounded functional on the
model that is invariant under the rational vectors `New.Space.ratVectors` and normalised;
`New.Space.θ` is a definite choice of one. A vector `f : 𝒮 V` applied to `x` is its theta function
θ(ϱ(x) f), not the integrable function `f.1 x = ⟨ϱ(x) vac, f⟩`.

## Main definitions and results

* `New.adelicSum`: multiplication by the idele `New.WeilData.scaleIdele` identifies complex
  coordinates, indexed by pairs (infinite place, index), times finite adelic vectors with `𝔸 ^ n`.
  The bicharacter and `New.vacuumFn` become products of those of `New.Fock.realHeisenberg` and
  `New.stdLattice.finHeisenberg` (`New.Heisenberg.OrthogonalSum`). This scaling turns the adelic
  Gaussian into the standard one (`New.WeilData.conj_scaleIdele_mul`).
* `New.adelicAction`: the adelic unitary group `New.G` acts on `𝔸 ^ n` by matrices, keeping the
  bicharacter and the measure, and `Δ` satisfies the identity of `New.Heisenberg.MultiplierAction`
  with trivial cocycle.
* `New.Space.omega_rho`, `New.Space.dataInner_omega`, `New.Space.dataInner_vacElem_omega_vacElem`:
  `ω g` takes `ϱ x` to `ϱ (g x)`, keeps the inner product, and has overlap `(conj (Δ g))⁻¹` with the
  vacuum.
* `New.Space.exists_isThetaFunctional`, `New.Space.IsThetaFunctional.eq_smul`: a theta functional
  exists, and every invariant functional is a multiple of it.
* `New.Space.dataInner_eq_quotMean`, `New.Space.hasSum_dataInner`: the inner product as a mean of
  theta functions, and the product of two theta values as a sum of inner products.

Notions from other files:
* `New.adelicHeisenberg`: the Heisenberg datum on adelic n-space with bicharacter β(x,y)=ψ(½ȷ
  h(y,x)), h being the standard hermitian form of signs s and ȷ = −ȷ̄ the element `j` of the Weil
  data.
* `New.Heisenberg.OrthogonalSum`: an isomorphism W₁ × W₂ ≃ W along which the bicharacter and the
  vacuum function of W are the products of those of W₁ and W₂.
* `New.Heisenberg.MultiplierAction`: an action of a group on W that keeps β and the measure, with a
  multiplier Δ that satisfies the cocycle identity of the Weil representation.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places; `New.Space.vecAtPoint` sends
  y in E^n to the adelic vector x⁻¹y.
* `New.Heisenberg.IsVacuum.Model`: the space of integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y),
  as a type.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-! ## The space 𝒮(V) and its operators -/

/-! ## Laws of the Weil representation -/

/-!
## Existence and uniqueness of theta functionals

The tool is Fourier analysis on the compact quotient of `𝔸^n` by `Λ = V.ratVectors`, whose
characters are `x ↦ β x (V.vecAtPoint γ) ^ 2`, `γ ∈ E^n` (`New.Space.isDualFamily_beta_sq`).
-/

/-!
## The theta functional of a space

* `New.lineTheta`, `New.exists_isThetaFunctional_signedSpace`: a theta functional of the standard
  space whose values on translates of the vacuum are products of rank one values; this fixes its
  phase.
-/

/-!
## Laws of theta functions

Convention: applying `f : 𝒮 V` to an adelic vector gives the theta function `f x = θ (ϱ x f)`, while
`f.1 x` is the value of the underlying integrable function.
-/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (c : ℂ) (x y : n → 𝔸 E) (f f' : 𝒮 V)

/-- The form ⟨f, f'⟩ on 𝒮(V) equals the mean of conj(f(x)) f'(x) over adelic vectors x modulo
the rational vectors of V, data being read as functions by f(x) = θ(ϱ(x)f). -/
lemma dataInner_eq_quotMean :
    V.dataInner f f' = quotMean V.ratVectors fun x : n → 𝔸 E ↦ f' x * conj (f x) := by
  -- The mean is `c ⟨f, f'⟩`, where `c` is the mean for the vacuum (`quotMean_eq_mul_modelInner`);
  -- here `c = 1`.
  obtain ⟨h_inv, h_mean⟩ := V.isThetaFunctional_rawTheta
  exact ((h_inv.quotMean_eq_mul_modelInner h_inv h_mean f f').trans (one_mul _)).symm

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.VacuumProjections
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- For a finite adelic vector `y`, the finite Heisenberg operator ϱ_f(y) = `finHeisenbergOp y`
equals ζ • ϱ(`finVec y`) for some complex number ζ of finite order. Here `finVec y` is the adelic
vector with zero real part and finite part αy, where α is the finite idele in the Weil data
`WeilData E`. -/
lemma exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho (y : n → 𝔸f E) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧ V.finHeisenbergOp y = ζ • V.ϱ (finVec y) :=
  ⟨semichar y, isOfFinOrder_semichar y, rfl⟩

/-- For a finite adelic vector y with y* y = 0, the finite Heisenberg operator ϱ_f(y) on 𝒮(V) equals
the Heisenberg operator ϱ of the adelic vector `finVec y = (0, αy)`. This vector has zero real part
and finite part αy, where α is the finite idele of the Weil data. -/
lemma finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero {y : n → 𝔸f E} (hy : star y ⬝ᵥ y = 0) :
    V.finHeisenbergOp y = V.ϱ (finVec y) := by
  rw [finHeisenbergOp, semichar_eq_one_of_dotProduct_self_eq_zero hy, one_smul]

/-! ### The projection above a set of finite places -/

/-! ### Real data and the vacuum -/

/-! ### Values of the projection, and the Weil operators on its image -/

open scoped _root_.Classical in
/-- P^S is the operator on 𝒮(V) given by the mean over y in Ô^n of the finite Heisenberg operators
ϱ_f at the part of y above S ∪ S̄. It fixes the translate ϱ_f(y) vac of the vacuum if the finite
vector y is integral at every place of S ∪ S̄ (that is, y lies in `integralBox n S.conjClosure`),
and annihilates it otherwise. -/
lemma projOn_finHeisenbergOp_vacElem (y : n → 𝔸f E) :
    V.projOn S (V.finHeisenbergOp y V.vacElem) =
      if y ∈ integralBox n S.conjClosure then V.finHeisenbergOp y V.vacElem else 0 := by
  rw [V.projOn_finHeisenbergOp V.projOn_vacElem, boxIndicator, ite_smul, one_smul, zero_smul]

attribute [local simp] _root_.GRHReadable.New.Space.finHeisenbergOp_add
lemma projOn_empty (f : 𝒮 V) : V.projOn ∅ f = f := by
  refine IsVacuum.ext ?_
  simp [projOn_val, mem_integralBox, idem_mul_mem_Ô]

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

end FinitePart

end New.Space

namespace New

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.NamedData
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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
lemma smul_schrodingerOp (c : ℂ) (f : 𝒮 V) :
  c • V.schrodingerOp S Ψ f = V.schrodingerOp S (c • Ψ) f := by simp

/-- For g ∈ GL_n(𝔸_f), take `localInner S` (∫ conj(Ψ) Ψ′ over the finite adelic vectors integral off
S, for the Haar measure giving Ô^n mass one) of the indicator of vectors integral at S against its
transform x ↦ indicator(g x). This equals `‖Δ_f(g_S)‖⁻²`, where `g_S` (`cutGL`) is `g` above `S` and
`1` elsewhere. Here `Δ_f` (`New.glMultiplier`) is χ_f(det u) for the chosen u with uÔ^n = Ô^n ∩
g_S⁻¹Ô^n. -/
lemma localInner_boxIndicator_mulVec (g : GL n (𝔸f E)) :
    localInner S (boxIndicator n S) (fun x : n → 𝔸f E ↦ boxIndicator n S (g.val *ᵥ x)) =
      ((‖glMultiplier (cutGL (idem_mul_self S) g)‖ ^ 2)⁻¹ : ℝ) := by
  classical
  -- Both sides are the volume of the set `A` of integral `x` with `g x` integral on `S`; for the
  -- right side this is `latticeMeasure_inter_eq_glMultiplier`.
  set A : Set (n → 𝔸f E) :=
    {x | (cutGL (idem_mul_self S) g).1 *ᵥ x ∈ stdLattice E n ∧ x ∈ stdLattice E n} with hA
  have hA_open : IsOpen A := (isOpen_stdLattice.preimage (by fun_prop)).inter isOpen_stdLattice
  have h_volume : (((‖glMultiplier (cutGL (idem_mul_self S) g)‖ ^ 2)⁻¹ : ℝ) : ℂ) =
      ∫ x : n → 𝔸f E, ((A.indicator 1 x : ℝ) : ℂ) ∂latticeMeasure E n := by
    rw [← latticeMeasure_inter_eq_glMultiplier, ← hA, integral_complex_ofReal,
      integral_indicator_one hA_open.measurableSet]
  -- The left side is the integral of the indicators over all vectors.
  rw [h_volume, localInner, ← integral_indicator isOpen_integralBox.measurableSet]
  congr
  -- Compare the two indicators place by place: the cut matrix acts as `g` on `S`, as one off `S`.
  simp [hA, Set.indicator, mem_Ô, cutGL, add_mulVec, ↓idem_mul_mem_Ô, apply_ite, mem_integralBox,
    smul_mulVec, mem_stdLattice, idem_apply]
  funext x
  rw [← ite_and, ← ite_and]
  refine if_congr ⟨fun ⟨⟨h_off, h_mul⟩, h_on⟩ ↦ ⟨fun i w ↦ ?_, fun i w ↦ ?_⟩,
    fun ⟨h_cut, h_int⟩ ↦ ⟨⟨fun i w _ ↦ h_int i w, fun i w hw ↦ ?_⟩, fun i w _ ↦ h_int i w⟩⟩ rfl rfl
  · by_cases hw : w ∈ S
    · simpa [hw] using h_mul i w hw
    · simpa [hw] using h_off i w hw
  · by_cases hw : w ∈ S
    · exact h_on i w hw
    · exact h_off i w hw
  · simpa [hw] using h_cut i w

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
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.MinorSecondOrder
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# One minor of a product of three exponentials, to second order

For an orthogonal projection `Q` and small matrices `A₁`, `A₂`, `A₃` we expand
`log det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` to second order. The rest vanishes to order three in
the `Aᵢ` and to order two in their parts that cross `Q`; Schwarz's lemma turns this into the bound
`O(δ ζ²)`, where `δ` bounds the `Aᵢ` and `ζ` bounds the commutators `⁅Q, Aᵢ⁆`. All norms are
Hilbert–Schmidt (Frobenius) norms, and no constant depends on the dimension.

The main result is `exists_det_one_add_proj_mul_eq_exp`. The order three is obtained by direct
estimates of the exponential series and of the integral that defines the logarithm. The rest
`logMinorRemainder` is a principal logarithm, holomorphic in the factor `τ` that scales the crossing
parts, and Schwarz's lemma is applied in `τ`.

Notions from other files:
* `logOneAdd M = ∫ s in 0..1, (1 + s M)⁻¹ M` is the matrix logarithm `log (1 + M)`, used for
  `‖M‖ ≤ 1 / 2`.
* `IsStarProjection Q` says that `Q` is an orthogonal projection: self-adjoint and idempotent.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Periods` for related work.
-/

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.Complex

namespace New.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {Q A A₁ A₂ A₃ L L' M S S' Y Y' : Matrix n n ℂ}
  {δ ζ ρ ρ' : ℝ}

/-! ### Expansion of a determinant to second order -/

/-- Let `Q` be an orthogonal projection and `Y = L + S + ⋯` an expansion in `ρ ≤ 1 / 3`. Then
`det (1 + Q Y)` is the exponential of `tr Q L + tr Q S - tr (Q L)² / 2 + r` with `‖r‖ ≤ 8 ρ³`. -/
lemma IsExpansion.exists_det_one_add_mul_eq_exp (hQ : IsStarProjection Q)
    (h : IsExpansion Q Y L S ρ) (hρ : ρ ≤ 1 / 3) :
    ∃ r : ℂ, (1 + Q * Y).det =
        cexp ((Q * L).trace + ((Q * S).trace - (Q * L * (Q * L)).trace / 2) + r) ∧
      ‖r‖ ≤ 8 * ρ ^ 3 := by
  have hQY : ‖Q * Y‖ ≤ 4 / 3 * ρ := norm_proj_mul_le hQ (h.norm_le hρ)
  have h_small : ‖Q * Y‖ ≤ 2⁻¹ := by linarith
  -- The rest has three parts: that of the logarithm, that of `tr Q Y`, and that of `tr (Q Y)²`.
  let rLog : ℂ := (logOneAdd (Q * Y)).trace - ((Q * Y).trace - (Q * Y * (Q * Y)).trace / 2)
  let rSquare : ℂ := (Q * (Y - L) * (Q * Y)).trace + (Q * L * (Q * (Y - L))).trace
  have h_square : (Q * Y * (Q * Y)).trace = (Q * L * (Q * L)).trace + rSquare := by
    simp only [rSquare, mul_sub, sub_mul, trace_sub]
    ring
  refine ⟨rLog + (Q * (Y - L - S)).trace - rSquare / 2, ?_, ?_⟩
  · rw [det_one_add_eq_exp_trace_logOneAdd h_small]
    congr 1
    simp only [rLog, h_square, mul_sub Q Y, mul_sub Q (Y - L) S, trace_sub]
    ring
  · have hQ_sub : ‖Q * (Y - L)‖ ≤ ρ ^ 2 := norm_proj_mul_le hQ h.norm_sub_linear_le
    have h_log : ‖rLog‖ ≤ 2 * (4 / 3 * ρ) ^ 3 :=
      (norm_trace_logOneAdd_sub_le h_small).trans (by gcongr)
    have h_rSquare : ‖rSquare‖ ≤ ρ ^ 2 * (4 / 3 * ρ) + ρ * ρ ^ 2 :=
      norm_add_le_of_le (norm_trace_mul_le hQ_sub hQY)
        (norm_trace_mul_le (norm_proj_mul_le hQ h.norm_linear_le) hQ_sub)
    calc ‖rLog + (Q * (Y - L - S)).trace - rSquare / 2‖
        ≤ 2 * (4 / 3 * ρ) ^ 3 + ρ ^ 3 + (ρ ^ 2 * (4 / 3 * ρ) + ρ * ρ ^ 2) / 2 := by
          grw [norm_sub_le, norm_add_le, norm_div, Complex.norm_ofNat, h_log,
            h.norm_trace_rest_le, h_rSquare]
      _ ≤ 8 * ρ ^ 3 := by nlinarith [pow_nonneg h.nonneg 3]

/-- Let `Q` be an orthogonal projection and let `A₁`, `A₂`, `A₃` have Frobenius norm at most
`ρ ≤ 1 / 10`. Then the minor `expMinor Q A₁ A₂ A₃ = det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` is the
exponential of `logMinorQuadratic Q A₁ A₂ A₃ + r` for some `r` with `‖r‖ ≤ 216 ρ³`. -/
lemma exists_expMinor_eq_cexp (hQ : IsStarProjection Q) (hρ : ρ ≤ 1 / 10)
    (h₁ : ‖A₁‖ ≤ ρ) (h₂ : ‖A₂‖ ≤ ρ) (h₃ : ‖A₃‖ ≤ ρ) :
    ∃ r : ℂ, expMinor Q A₁ A₂ A₃ = cexp (logMinorQuadratic Q A₁ A₂ A₃ + r) ∧
      ‖r‖ ≤ 216 * ρ ^ 3 := by
  have h_exp {A : Matrix n n ℂ} (hA : ‖A‖ ≤ ρ) :
      IsExpansion Q (NormedSpace.exp A - 1) A ((2 : ℂ)⁻¹ • (A * A)) ρ :=
    isExpansion_exp hQ hA (by linarith)
  have hρ_le_third : ρ ≤ 1 / 3 := by linarith
  let L : Matrix n n ℂ := A₁ + A₂ + A₃
  let S : Matrix n n ℂ :=
    (2 : ℂ)⁻¹ • (A₁ * A₁) + (2 : ℂ)⁻¹ • (A₂ * A₂) + A₁ * A₂ + (2 : ℂ)⁻¹ • (A₃ * A₃) + (A₁ + A₂) * A₃
  have h_product : IsExpansion Q
      (NormedSpace.exp A₁ * NormedSpace.exp A₂ * NormedSpace.exp A₃ - 1) L S (ρ + ρ + ρ) :=
    ((h_exp h₁).mul hQ (h_exp h₂) hρ_le_third hρ_le_third).mul hQ (h_exp h₃) (by linarith)
      hρ_le_third
  -- The square `tr (∑ Q Aᵢ)² / 2` is a sum over `i ≤ j`, as the trace is cyclic.
  have h_main : (Q * L).trace + ((Q * S).trace - (Q * L * (Q * L)).trace / 2) =
      logMinorQuadratic Q A₁ A₂ A₃ := by
    simp only [L, S, logMinorQuadratic, crossTraceSum, crossTrace_eq_trace_sub_trace, mul_add,
      add_mul, trace_add, mul_smul_comm, trace_smul, smul_eq_mul, trace_mul_comm (Q * A₂) (Q * A₁),
      trace_mul_comm (Q * A₃) (Q * A₁), trace_mul_comm (Q * A₃) (Q * A₂)]
    ring
  obtain ⟨r, h_det, hr⟩ := h_product.exists_det_one_add_mul_eq_exp hQ (by linarith)
  exact ⟨r, by rw [expMinor, h_det, h_main], hr.trans_eq (by ring)⟩

/-- Let `Q` be an orthogonal projection and let `A₁`, `A₂`, `A₃` have Frobenius norm at most
`ρ ≤ 1 / 10`. Then the minor `expMinor Q A₁ A₂ A₃ = det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` is the
exponential of the traces `logMinorQuadratic` of first and second order in the `Aᵢ` plus the rest
`logMinorRemainder`, the principal logarithm of the minor divided by `exp logMinorQuadratic`. -/
lemma expMinor_eq_cexp_logMinorQuadratic_add_logMinorRemainder (hQ : IsStarProjection Q)
    (hρ : ρ ≤ 1 / 10) (h₁ : ‖A₁‖ ≤ ρ) (h₂ : ‖A₂‖ ≤ ρ) (h₃ : ‖A₃‖ ≤ ρ) :
    expMinor Q A₁ A₂ A₃ = cexp (logMinorQuadratic Q A₁ A₂ A₃ + logMinorRemainder Q A₁ A₂ A₃) := by
  obtain ⟨r, h_minor, -⟩ := exists_expMinor_eq_cexp hQ hρ h₁ h₂ h₃
  have h_quotient : expMinor Q A₁ A₂ A₃ * cexp (-logMinorQuadratic Q A₁ A₂ A₃) = cexp r := by
    rw [h_minor, ← Complex.exp_add, add_neg_cancel_comm]
  rw [Complex.exp_add, logMinorRemainder, h_quotient, exp_log (exp_ne_zero r), h_minor,
    Complex.exp_add]

/-- Let `Q` be an orthogonal projection and let `A₁`, `A₂`, `A₃` have Frobenius norm at most
`ρ ≤ 1 / 10`. Then the rest `logMinorRemainder Q A₁ A₂ A₃`, the sum of the terms of order three and
more in `log det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))`, has norm at most `216 ρ³`. -/
lemma norm_logMinorRemainder_le_of_norm_le (hQ : IsStarProjection Q) (hρ : ρ ≤ 1 / 10)
    (h₁ : ‖A₁‖ ≤ ρ) (h₂ : ‖A₂‖ ≤ ρ) (h₃ : ‖A₃‖ ≤ ρ) :
    ‖logMinorRemainder Q A₁ A₂ A₃‖ ≤ 216 * ρ ^ 3 := by
  obtain ⟨r, h_minor, hr⟩ := exists_expMinor_eq_cexp hQ hρ h₁ h₂ h₃
  have hρ_nonneg : 0 ≤ ρ := (norm_nonneg A₁).trans h₁
  have hr_small : ‖r‖ ≤ 216 * (1 / 10) ^ 3 := hr.trans (by gcongr)
  -- As `r` is small, it is the principal logarithm of `exp r`.
  have h_im : |r.im| < Real.pi := by linarith [abs_im_le_norm r, Real.pi_gt_three]
  have h_rest : logMinorRemainder Q A₁ A₂ A₃ = r := by
    rw [logMinorRemainder, h_minor, ← Complex.exp_add, add_neg_cancel_comm,
      log_exp (neg_lt_of_abs_lt h_im) (lt_of_abs_lt h_im).le]
  rwa [h_rest]

/-- Let `Q` be an orthogonal projection and let `A₁`, `A₂`, `A₃` have Frobenius norm at most
`ρ ≤ 1 / 10`. Then the minor `expMinor Q A₁ A₂ A₃ = det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` divided
by the exponential of `logMinorQuadratic Q A₁ A₂ A₃ = ∑ᵢ tr Q Aᵢ + ∑'_{i ≤ j} tr Q Aᵢ (1 - Q) Aⱼ`
(the terms `i = j` halved) lies in the slit plane, away from the cut of the principal logarithm. -/
lemma expMinor_mul_mem_slitPlane (hQ : IsStarProjection Q) (hρ : ρ ≤ 1 / 10)
    (h₁ : ‖A₁‖ ≤ ρ) (h₂ : ‖A₂‖ ≤ ρ) (h₃ : ‖A₃‖ ≤ ρ) :
    expMinor Q A₁ A₂ A₃ * cexp (-logMinorQuadratic Q A₁ A₂ A₃) ∈ slitPlane := by
  obtain ⟨r, h_minor, hr⟩ := exists_expMinor_eq_cexp hQ hρ h₁ h₂ h₃
  have hρ_nonneg : 0 ≤ ρ := (norm_nonneg A₁).trans h₁
  have hr_small : ‖r‖ ≤ 216 * (1 / 10) ^ 3 := hr.trans (by gcongr)
  have h_near : ‖cexp r - 1‖ < 1 := by
    linarith [Complex.norm_exp_sub_one_le (x := r) (by linarith)]
  rw [h_minor, ← Complex.exp_add, add_neg_cancel_comm, ← add_sub_cancel 1 (cexp r)]
  exact mem_slitPlane_of_norm_lt_one h_near

/-- If `Q` is idempotent and commutes with `A₁`, `A₂`, `A₃`, then the rest
`logMinorRemainder Q A₁ A₂ A₃` vanishes. -/
lemma logMinorRemainder_eq_zero (hQ : IsIdempotentElem Q)
    (h₁ : Commute Q A₁) (h₂ : Commute Q A₂) (h₃ : Commute Q A₃) :
    logMinorRemainder Q A₁ A₂ A₃ = 0 := by
  -- The minor is `exp tr Q (A₁ + A₂ + A₃)`, and the terms of second order vanish.
  have h_mul {X Y : Matrix n n ℂ} (hX : Commute Q X) :
      1 + Q * (X * Y - 1) = (1 + Q * (X - 1)) * (1 + Q * (Y - 1)) := by
    linear_combination (norm := noncomm_ring)
      Q * hX.eq * (Y - 1) - hQ.eq * X * (Y - 1) + hQ.eq * (Y - 1)
  have h_minor : expMinor Q A₁ A₂ A₃ = cexp (Q * (A₁ + A₂ + A₃)).trace := by
    rw [expMinor, h_mul (h₁.exp_right.mul_right h₂.exp_right), h_mul h₁.exp_right,
      one_add_mul_exp_sub_one hQ h₁, one_add_mul_exp_sub_one hQ h₂, one_add_mul_exp_sub_one hQ h₃,
      det_mul, det_mul]
    simp only [det_exp, mul_add, trace_add, Complex.exp_add]
  have h_cross {A : Matrix n n ℂ} (hA : Commute Q A) (B : Matrix n n ℂ) : crossTrace Q A B = 0 := by
    rw [crossTrace, hA.eq, mul_assoc A, hQ.mul_one_sub_self, mul_zero, zero_mul, trace_zero]
  simp [logMinorRemainder, logMinorQuadratic, crossTraceSum, h_minor, h_cross h₁, h_cross h₂,
    h_cross h₃, ← Complex.exp_add]

/-! ### Scaling the crossing parts -/

/-- Let `Q` be an orthogonal projection, `0 < ζ < δ ≤ 1 / 20`, and let `A₁`, `A₂`, `A₃` have
Frobenius norm at most `δ` and commutators with `Q` of Frobenius norm at most `ζ`. Then
`logMinorRemainder Q A₁ A₂ A₃`, the sum of the terms of order three and more in
`log det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))`, has norm at most `216 (2 δ)³ (ζ / δ)²`. -/
lemma norm_logMinorRemainder_le (hQ : IsStarProjection Q) (hδ : δ ≤ 1 / 20) (hζ : 0 < ζ)
    (hζδ : ζ < δ) (h₁ : ‖A₁‖ ≤ δ) (h₂ : ‖A₂‖ ≤ δ) (h₃ : ‖A₃‖ ≤ δ)
    (hζ₁ : ‖⁅Q, A₁⁆‖ ≤ ζ) (hζ₂ : ‖⁅Q, A₂⁆‖ ≤ ζ) (hζ₃ : ‖⁅Q, A₃⁆‖ ≤ ζ) :
    ‖logMinorRemainder Q A₁ A₂ A₃‖ ≤ 216 * (2 * δ) ^ 3 * (ζ / δ) ^ 2 := by
  -- Multiply the crossing parts by `τ` with `ζ ‖τ‖ < δ`. The rest `f τ` is holomorphic, bounded,
  -- even and zero at the origin, so Schwarz's lemma bounds `f 1`.
  let f (τ : ℂ) : ℂ := logMinorRemainder Q (scaleCross Q A₁ τ) (scaleCross Q A₂ τ)
    (scaleCross Q A₃ τ)
  have hQ_idem : IsIdempotentElem Q := hQ.isIdempotentElem
  have h_double : 2 * δ ≤ 1 / 10 := by linarith
  have h_norm {A : Matrix n n ℂ} (hA : ‖A‖ ≤ δ) (hζA : ‖⁅Q, A⁆‖ ≤ ζ) {τ : ℂ}
      (hτ : τ ∈ Metric.ball (0 : ℂ) (δ / ζ)) : ‖scaleCross Q A τ‖ ≤ 2 * δ :=
    norm_scaleCross_le hQ hA hζA ((lt_div_iff₀ hζ).1 (mem_ball_zero_iff.1 hτ)).le
  have h_holomorphic : DifferentiableOn ℂ f (Metric.ball 0 (δ / ζ)) :=
    (differentiable_expMinor_scaleCross.mul
      differentiable_logMinorQuadratic_scaleCross.neg.cexp).differentiableOn.clog fun τ hτ ↦
        expMinor_mul_mem_slitPlane hQ h_double
          (h_norm h₁ hζ₁ hτ) (h_norm h₂ hζ₂ hτ) (h_norm h₃ hζ₃ hτ)
  have h_bound (τ : ℂ) (hτ : τ ∈ Metric.ball (0 : ℂ) (δ / ζ)) : ‖f τ‖ ≤ 216 * (2 * δ) ^ 3 :=
    norm_logMinorRemainder_le_of_norm_le hQ h_double
      (h_norm h₁ hζ₁ hτ) (h_norm h₂ hζ₂ hτ) (h_norm h₃ hζ₃ hτ)
  have h_zero : f 0 = 0 :=
    logMinorRemainder_eq_zero hQ_idem (commute_scaleCross_zero hQ_idem)
      (commute_scaleCross_zero hQ_idem) (commute_scaleCross_zero hQ_idem)
  have h_even (τ : ℂ) : f (-τ) = f τ := logMinorRemainder_scaleCross_neg hQ_idem τ
  simpa [f, scaleCross_one] using norm_le_mul_sq_of_even h_holomorphic h_even h_zero h_bound
    (z := 1) (by simpa [one_lt_div hζ])

/-- Let `Q` be an orthogonal projection, `δ ≤ 1 / 20`, and let `A₁`, `A₂`, `A₃` have Frobenius norm
at most `δ` and commutators with `Q` of Frobenius norm at most `ζ`. Then
`det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` is the exponential of
`∑ᵢ tr Q Aᵢ + ∑'_{i ≤ j} tr Q Aᵢ (1 - Q) Aⱼ + r` with `‖r‖ ≤ 10⁴ δ ζ²`, where `∑'` halves the terms
`i = j`; the second sum is `crossTraceSum Q A₁ A₂ A₃`. -/
theorem exists_det_one_add_proj_mul_eq_exp (hQ : IsStarProjection Q) (hδ : δ ≤ 1 / 20)
    (h₁ : ‖A₁‖ ≤ δ) (h₂ : ‖A₂‖ ≤ δ) (h₃ : ‖A₃‖ ≤ δ)
    (hζ₁ : ‖⁅Q, A₁⁆‖ ≤ ζ) (hζ₂ : ‖⁅Q, A₂⁆‖ ≤ ζ) (hζ₃ : ‖⁅Q, A₃⁆‖ ≤ ζ) :
    ∃ r : ℂ, (1 + Q * (NormedSpace.exp A₁ * NormedSpace.exp A₂ * NormedSpace.exp A₃ - 1)).det =
        cexp ((Q * (A₁ + A₂ + A₃)).trace + crossTraceSum Q A₁ A₂ A₃ + r) ∧
      ‖r‖ ≤ 10 ^ 4 * δ * ζ ^ 2 := by
  have hδ_small : δ ≤ 1 / 10 := by linarith
  refine ⟨logMinorRemainder Q A₁ A₂ A₃, by simpa only [expMinor, logMinorQuadratic] using
    expMinor_eq_cexp_logMinorQuadratic_add_logMinorRemainder hQ hδ_small h₁ h₂ h₃, ?_⟩
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg A₁).trans h₁
  -- For `δ ≤ ζ` the bound of third order is enough, and for `ζ = 0` the `Aᵢ` commute with `Q`.
  rcases le_or_gt δ ζ with hδζ | hζδ
  · calc ‖logMinorRemainder Q A₁ A₂ A₃‖ ≤ 216 * δ * δ ^ 2 :=
          (norm_logMinorRemainder_le_of_norm_le hQ hδ_small h₁ h₂ h₃).trans_eq (by ring)
      _ ≤ 10 ^ 4 * δ * ζ ^ 2 := by
          gcongr
          norm_num
  rcases ((norm_nonneg ⁅Q, A₁⁆).trans hζ₁).eq_or_lt with rfl | hζ
  · simp [logMinorRemainder_eq_zero hQ.isIdempotentElem, commute_iff_lie_eq, norm_le_zero_iff.1 hζ₁,
      norm_le_zero_iff.1 hζ₂, norm_le_zero_iff.1 hζ₃]
  · calc ‖logMinorRemainder Q A₁ A₂ A₃‖ ≤ 216 * (2 * δ) ^ 3 * (ζ / δ) ^ 2 :=
          norm_logMinorRemainder_le hQ hδ hζ hζδ h₁ h₂ h₃ hζ₁ hζ₂ hζ₃
      _ = 1728 * δ * ζ ^ 2 := by
          field_simp [(hζ.trans hζδ).ne']
          norm_num
      _ ≤ 10 ^ 4 * δ * ζ ^ 2 := by nlinarith [mul_nonneg hδ_nonneg (sq_nonneg ζ)]

end New.DiscreteSeries

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.Positions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Positions of a smaller unitary group, and the two traces

A position of `U(η)` in `U(ε)` consists of independent vectors `v₁, …, v_{j₀}` and an isometry `i₀`
into their orthogonal complement. It is stationary for two weights `μ`, `μ'` if `μ` moves `v_j` to
`v_{j + 1}` for `j < j₀` and compresses to `μ'` on the image of `i₀`, and `i₀` is the identity on
the common coordinates `X`. For a matrix `Y` that lowers the flag of the `v_j` together with its
adjoint, and induces `Y'` on the image of `i₀`, we compute `tr Y - tr Y'` and `tr μ Y - tr μ' Y'`.

Notions from other files:
* `signMatrix ε` is the diagonal matrix of the signs `ε i = ±1`, and `USign ε` its unitary group.
* `HCParam ε` consists of the integer vectors on `n`, used as doubled Harish-Chandra parameters
  `l = 2 λ`; `l.lowestKType` is the weight of the lowest `K`-type and `intDiagonal w` the diagonal
  matrix of a weight `w`.
* `l.phase k (Y, Y')` is `tr μ Y - tr μ' Y'` for the weights `μ`, `μ'` of the lowest `K`-types of
  `l` and `k`.
-/

noncomputable section

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate

namespace New.DiscreteSeries

variable {n m X : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

variable {ε : n → ℤˣ} {η : m → ℤˣ} {d : ℕ} {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}

section Adjoint

lemma trace_formAdjoint (Y : Matrix n n ℂ) : (formAdjoint ε ε Y).trace = conj Y.trace := by
  rw [formAdjoint, trace_mul_cycle, signMatrix_mul_self, Matrix.one_mul, trace_conjTranspose,
    starRingEnd_apply]

lemma formAdjoint_intDiagonal (w : n → ℤ) : formAdjoint ε ε (intDiagonal w) = intDiagonal w := by
  have h_comm : signMatrix ε * (intDiagonal w)ᴴ = intDiagonal w * signMatrix ε := by
    simp [signMatrix, diagonal_conjTranspose, mul_comm]
  rw [formAdjoint, h_comm, Matrix.mul_assoc, signMatrix_mul_self, Matrix.mul_one]

/-- Let `τ` take values among the coordinates of sign `+1`. Then the adjoint for the forms `ε` and
`1` of the matrix with columns the standard vectors at `τ x` is its usual adjoint. -/
lemma formAdjoint_inclMatrix [Fintype X] [DecidableEq X] {τ : X → n} (hτ : ∀ x : X, ε (τ x) = 1) :
    formAdjoint ε 1 (inclMatrix ℂ τ) = (inclMatrix ℂ τ)ᴴ := by
  ext x i
  rcases eq_or_ne i (τ x) with rfl | hi
  · simp [formAdjoint, signMatrix, inclMatrix, one_apply, hτ]
  · simp [formAdjoint, signMatrix, inclMatrix, one_apply, hi, hi.symm]

end Adjoint

namespace IsPosition

/-- Let `(v, i₀)` be a position (`IsPosition`): the columns `v₁, …, v_{j₀}` of `v`, where
`j₀ = d + 1`, are independent with vanishing pairings for the form with signs `ε`, except that of
`v_{j₀}` with itself, and `i₀` is an isometry into their orthogonal complement. Let `Y` map the
span of the `v_j` into `A`, the span of the first `j₀ - 1` of them (the columns of `initCols v`),
with matrix `N`, and let it act by `Y'` on the image of `i₀` modulo `A` (`InducesOn`). If `M`
vanishes on `A` and has its image in the orthogonal complement of `A`, then
`tr M Y = tr (i₀† M i₀) Y'`, with `i₀†` the adjoint for the two forms. -/
lemma trace_mul_eq_of_mul_initCols_eq_zero (hP : IsPosition ε η d v i₀) {M Y : Matrix n n ℂ}
    {Y' : Matrix m m ℂ} {N : Matrix (Fin d) (Fin (d + 1)) ℂ} (hN : Y * v = initCols v * N)
    (hY' : InducesOn d v i₀ Y Y') (h_ker : M * initCols v = 0)
    (h_range : (initCols v)ᴴ * signMatrix ε * M = 0) :
    (M * Y).trace = (formAdjoint ε η i₀ * M * i₀ * Y').trace := by
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin d) m ℂ, Y * i₀ = i₀ * Y' + initCols v * C := hY'
  obtain ⟨W, hW⟩ := hP.hasLeftInv
  -- `T` gives the coordinates of the columns of `M` along `i₀` and `v₁, …, v_{j₀}`.
  obtain ⟨T, rfl⟩ : ∃ T : Matrix (m ⊕ Fin (d + 1)) n ℂ, M = fromCols i₀ v * T :=
    hP.exists_eq_of_orthogonal h_range
  have hT_coord : T = W * (fromCols i₀ v * T) := by rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hT_ker : T * initCols v = 0 := by
    rw [hT_coord, Matrix.mul_assoc, h_ker, Matrix.mul_zero]
  have hT_top : formAdjoint ε η i₀ * (fromCols i₀ v * T) = toRows₁ T := by
    rw [← Matrix.mul_assoc, mul_fromCols, hP.formAdjoint_mul_self, hP.formAdjoint_mul_vec,
      ← fromRows_toRows T, fromCols_mul_fromRows]
    simp
  have h_blocks : T * (Y * fromCols i₀ v) = fromCols (T * i₀ * Y') 0 := by
    rw [mul_fromCols, hN, hC, mul_fromCols]
    simp [Matrix.mul_add, ← Matrix.mul_assoc, hT_ker]
  calc (fromCols i₀ v * T * Y).trace = (T * (Y * fromCols i₀ v)).trace := by
        rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    _ = (toRows₁ T * i₀ * Y').trace := by
        rw [h_blocks]
        simp [trace, Fintype.sum_sum_type, mul_apply]
    _ = (formAdjoint ε η i₀ * (fromCols i₀ v * T) * i₀ * Y').trace := by rw [hT_top]

/-- Let `(v, i₀)` be a position (`IsPosition`): the columns `v₁, …, v_{j₀}` of `v`, where
`j₀ = d + 1`, are independent with vanishing pairings for the form with signs `ε`, except that of
`v_{j₀}` with itself, and `i₀` is an isometry into their orthogonal complement. Let `i₀†` be its
adjoint for the two forms, and let `μ` be self-adjoint and send each `v_j`, for `j < j₀`, to
`v_{t j}`, where `t` is any map of indices. Let `Y` and its adjoint `Y†` map the span of all the
`v_j` into the span `A` of the first `j₀ - 1` of them, with the matrices `N` and `N'`, and let
`Y` act by `Y'` on the image of `i₀` modulo `A` (`InducesOn`). Then
`tr μ Y = tr (i₀† μ i₀) Y' + ∑ N j (t j) + conj (∑ N' j (t j))`. The terms come from a split of
`μ` into a self-adjoint rest that vanishes on `A`, its part `μ₁` on `A`, and the adjoint of
`μ₁`. -/
lemma trace_mul_eq_trace_add_sum_of_inducesOn (hP : IsPosition ε η d v i₀) {μ Y : Matrix n n ℂ}
    {Y' : Matrix m m ℂ} {t : Fin d → Fin (d + 1)} {N N' : Matrix (Fin d) (Fin (d + 1)) ℂ}
    (hμ : formAdjoint ε ε μ = μ) (ht : μ * initCols v = v.submatrix id t)
    (hY' : InducesOn d v i₀ Y Y') (hN : Y * v = initCols v * N)
    (hN' : formAdjoint ε ε Y * v = initCols v * N') :
    (μ * Y).trace = (formAdjoint ε η i₀ * μ * i₀ * Y').trace + ∑ a : Fin d, N a (t a) +
      conj (∑ a : Fin d, N' a (t a)) := by
  obtain ⟨Z, hZ_zero, hZ_one⟩ : ∃ Z : Matrix (Fin d) n ℂ, Z * i₀ = 0 ∧ Z * initCols v = 1 :=
    hP.exists_mul_eq_zero_and_mul_initCols_eq_one
  -- `μ₁` is `μ` on `A` and `0` on a complement of `A` that contains the image of `i₀`.
  set μ₁ : Matrix n n ℂ := μ * initCols v * Z with hμ₁
  have h_on_flag : μ₁ * initCols v = μ * initCols v := by simp [hμ₁, Matrix.mul_assoc, hZ_one]
  have h_on_range : μ₁ * i₀ = 0 := by simp [hμ₁, Matrix.mul_assoc, hZ_zero]
  -- The image of `μ₁` lies in `A_{≤ j₀}`, so `μ₁†` vanishes on `A` and on the image of `i₀`.
  have h_adj_zero {p : Type} {A : Matrix n p ℂ} (hA : vᴴ * signMatrix ε * A = 0) :
      formAdjoint ε ε μ₁ * A = 0 := by
    have h_zero : (v.submatrix id t)ᴴ * signMatrix ε * A = 0 := congrArg (·.submatrix t id) hA
    simp only [Matrix.mul_assoc] at h_zero
    simp only [formAdjoint, hμ₁, ht, conjTranspose_mul, Matrix.mul_assoc, h_zero, Matrix.mul_zero]
  have h_adj_flag : formAdjoint ε ε μ₁ * initCols v = 0 := h_adj_zero hP.orthogonal_initCols
  have h_adj_range : formAdjoint ε ε μ₁ * i₀ = 0 := h_adj_zero hP.vec_orthogonal
  -- The rest is self-adjoint and vanishes on `A`, so its image is orthogonal to `A`.
  set M : Matrix n n ℂ := μ - μ₁ - formAdjoint ε ε μ₁ with hM
  have hM_adj : formAdjoint ε ε M = M := by
    rw [hM, formAdjoint_sub, formAdjoint_sub, formAdjoint_formAdjoint, hμ, sub_right_comm]
  have hM_ker : M * initCols v = 0 := by simp [hM, Matrix.sub_mul, h_on_flag, h_adj_flag]
  have hM_range : (initCols v)ᴴ * signMatrix ε * M = 0 := by
    rw [← hM_adj, formAdjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (signMatrix ε) (signMatrix ε), signMatrix_mul_self]
    simp [← conjTranspose_mul, hM_ker]
  have hM_on_range : M * i₀ = μ * i₀ := by simp [hM, Matrix.sub_mul, h_on_range, h_adj_range]
  have h_middle : (M * Y).trace = (formAdjoint ε η i₀ * μ * i₀ * Y').trace := by
    rw [hP.trace_mul_eq_of_mul_initCols_eq_zero hN hY' hM_ker hM_range, Matrix.mul_assoc _ M,
      hM_on_range, ← Matrix.mul_assoc]
  -- `Y μ₁` sends `v_j` to `Y v_{t j}` and vanishes on the complement.
  have h_trace_μ₁_mul {Y₀ : Matrix n n ℂ} {N₀ : Matrix (Fin d) (Fin (d + 1)) ℂ}
      (hN₀ : Y₀ * v = initCols v * N₀) : (μ₁ * Y₀).trace = ∑ a : Fin d, N₀ a (t a) := by
    have h_cols : Y₀ * v.submatrix id t = initCols v * N₀.submatrix id t :=
      congrArg (·.submatrix id t) hN₀
    calc (μ₁ * Y₀).trace = (initCols v * N₀.submatrix id t * Z).trace := by
          rw [trace_mul_comm, hμ₁, ht, ← Matrix.mul_assoc, h_cols]
      _ = (N₀.submatrix id t).trace := by rw [trace_mul_cycle, hZ_one, Matrix.one_mul]
      _ = ∑ a : Fin d, N₀ a (t a) := rfl
  have h_trace_adjoint_mul :
      (formAdjoint ε ε μ₁ * Y).trace = conj (∑ a : Fin d, N' a (t a)) := by
    rw [← h_trace_μ₁_mul hN', ← trace_formAdjoint (ε := ε), formAdjoint_mul (η := ε),
      formAdjoint_formAdjoint, trace_mul_comm]
  rw [← h_middle, ← h_trace_μ₁_mul hN, ← h_trace_adjoint_mul, hM, Matrix.sub_mul, Matrix.sub_mul,
    trace_sub, trace_sub]
  ring

end IsPosition

variable {l : HCParam ε} {k : HCParam η} {L L' : ℕ} {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m}

/-- Let `(v, i₀)` be a position of `U(η)` in `U(ε)` (`IsPosition`): the columns `v₁, …, v_{j₀}` of
`v`, where `j₀ = d + 1`, are independent with vanishing pairings for the form with signs `ε`,
except that of `v_{j₀}` with itself, and `i₀` is an isometry into their orthogonal complement. Let
`Y` and its adjoint `Y†` for the form lower the flag of the `v_j` (`LowersFlag`: each `v_j` goes
into the span of the earlier ones), and let `Y` act by `Y'` on the image of `i₀` modulo the span of
`v₁, …, v_{j₀ - 1}` (`InducesOn`). Then `tr Y = tr Y'`. -/
lemma IsPosition.trace_eq (hP : IsPosition ε η d v i₀) {Y : Matrix n n ℂ} {Y' : Matrix m m ℂ}
    {σ σ' : ℂ} (hY : LowersFlag d v Y σ) (hY' : InducesOn d v i₀ Y Y')
    (hYadj : LowersFlag d v (formAdjoint ε ε Y) σ') : Y.trace = Y'.trace := by
  obtain ⟨N, hN_tri, hN, -⟩ := hY
  obtain ⟨N', hN'_tri, hN', -⟩ := hYadj
  -- Split the identity, which keeps each `v_j`: the three terms are the traces of `Y` on `A^⊥ / A`,
  -- on `A = A_{≤ j₀ - 1}` and on `ℂ^n / A^⊥`. The last two vanish, as `Y`, `Y†` lower the flag.
  have h_split : ((1 : Matrix n n ℂ) * Y).trace =
      (formAdjoint ε η i₀ * (1 : Matrix n n ℂ) * i₀ * Y').trace +
        ∑ a : Fin d, N a a.castSucc + conj (∑ a : Fin d, N' a a.castSucc) :=
    hP.trace_mul_eq_trace_add_sum_of_inducesOn formAdjoint_one (Matrix.one_mul (initCols v)) hY' hN
      hN'
  have hN_diag (a : Fin d) : N a a.castSucc = 0 := hN_tri a a.castSucc le_rfl
  have hN'_diag (a : Fin d) : N' a a.castSucc = 0 := hN'_tri a a.castSucc le_rfl
  simpa [hP.formAdjoint_mul_self, hN_diag, hN'_diag] using h_split

/-- Let `μ`, `μ'` be the weights of the lowest `K`-types of the parameters `l` of `U(ε)` and `k` of
`U(η)`, as diagonal matrices. Let `(v, i₀)` be a stationary position (`IsStationary`): a position in
which `μ v_j = v_{j + 1}` for `j < j₀ = d + 1`, and `i₀† μ i₀ = μ'`. Let `Y` and its adjoint `Y†`
lower the flag of the `v_j` (`LowersFlag`), with sums `σ` and `σ'` of the coefficients next to the
diagonal, and let `Y` act by `Y'` on the image of `i₀` modulo the span of `v₁, …, v_{j₀ - 1}`
(`InducesOn`). Then the phase `l.phase k (Y, Y') = tr μ Y - tr μ' Y'` equals `σ + conj σ'`. -/
lemma IsStationary.phase_eq (hP : IsStationary l k e e' d v i₀) {Y : Matrix n n ℂ}
    {Y' : Matrix m m ℂ} {σ σ' : ℂ} (hY : LowersFlag d v Y σ) (hY' : InducesOn d v i₀ Y Y')
    (hYadj : LowersFlag d v (formAdjoint ε ε Y) σ') : l.phase k (Y, Y') = σ + conj σ' := by
  obtain ⟨N, -, hN, hσ⟩ := hY
  obtain ⟨N', -, hN', hσ'⟩ := hYadj
  -- The weight moves `v_j` to `v_{j + 1}`.
  have h_split : (intDiagonal l.lowestKType * Y).trace =
      (formAdjoint ε η i₀ * intDiagonal l.lowestKType * i₀ * Y').trace +
        ∑ a : Fin d, N a a.succ + conj (∑ a : Fin d, N' a a.succ) :=
    hP.trace_mul_eq_trace_add_sum_of_inducesOn (formAdjoint_intDiagonal l.lowestKType) hP.shift hY'
      hN hN'
  rw [HCParam.phase, h_split, hP.adjoint_weight_mul_eq, hσ, hσ']
  ring

end New.DiscreteSeries

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Appendix.DiscreteSeries.StationaryPosition
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.GlModule.IsCompactPrimitive _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.kTypeNormSq_pos _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The stationary position

For weights `μ` and `μ'` on opposite sides of `0`, with alternating signs on each side, there is a
position `(v, i₀)` in which `μ` moves each vector `v_j` to `v_{j + 1}` for `j < j₀`, where
`j₀ = d + 1` is the number of vectors, and `i₀` compresses `μ` to `μ'`
(`IsSteep.exists_isStationary`). The weight `μ` is realized as multiplication by `t` on
polynomials, and the form as a sum of residues.

Throughout, `p = nodal univ μ` and `q = nodal univ μ'` are the monic polynomials with the roots
`μ i` and `μ' j`, and `q_j = nodal (univ.erase j) μ'` is `q / (t - μ' j)`. The roots are indexed
from `0`, the vectors `v₁, …, v_{j₀}` from `1`. The vector `polyVec μ μ' F` is written `[F]`, and
`alternatingSignForm x y` is written `⟨x, y⟩`.

Notions from other files:

* `l.lowestKType`: the highest weight of the lowest `K`-type for the doubled Harish-Chandra
  parameter `l = 2 λ : HCParam ε`, a vector of integers; `intDiagonal` turns it into a diagonal
  matrix.
* `IsSteep l B e`: on `X` the signs `ε` are `+1` and that weight is `0`; on `Fin L` the signs
  are `+, -, …` and the weight decreases strictly in `[-3 B, -B]`.
* `IsPosition ε η d v i₀`: the ranks differ by `2 d + 1`, the columns of `v` are independent, their
  products vanish except that the last column has norm `±1`, and `i₀` is an isometry into their
  orthogonal complement.
* `signMatrix ε` is the diagonal matrix of the signs `ε`, and `formAdjoint ε η A` is the adjoint
  `A†` for the hermitian forms with the signs `ε` and `η`.
-/

noncomputable section

open _root_.GRHReadable.Finset _root_.Finset _root_.Lagrange

namespace New.DiscreteSeries

section Matrices

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate

variable {n m X : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε} {k : HCParam η} {L L' d : ℕ}
  {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m} {B D : ℝ} {μ : Fin L → ℝ} {μ' : Fin L' → ℝ}

/-- If `l` is steep, so that the signs `ε` are `+1` on `X` and alternate on `Fin L`, the hermitian
form with the matrix `signMatrix ε = diag ε`, taken on a column of `A` and a column of `A'`, is the
standard form on the coordinates in `X` plus the alternating form on the others. -/
lemma IsSteep.conjTranspose_mul_signMatrix_mul_apply {α β : Type} (hl : IsSteep l B e)
    (A : Matrix n α ℂ) (A' : Matrix n β ℂ) (a : α) (b : β) :
    (Aᴴ * signMatrix ε * A') a b =
      ∑ x : X, conj (A (e (Sum.inl x)) a) * A' (e (Sum.inl x)) b +
        ∑ i : Fin L, (-1) ^ i.val * (conj (A (e (Sum.inr i)) a) * A' (e (Sum.inr i)) b) := by
  rw [mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
  simp [signMatrix, hl.sign_inl, hl.sign_inr, mul_comm, mul_left_comm]

/-- Let `l` be steep, so that through `e : X ⊕ Fin L ≃ n` the signs `ε` are `+1` on `X` and
`+, -, …` on `Fin L`. Let the column `a` of `A` vanish on `X` and have the real coordinates `f i`
on `Fin L`, and let the column `b` of `A'` have the real coordinates `g i` on `Fin L`. Then the
hermitian form with the matrix `signMatrix ε = diag ε` takes on the two columns the value
`alternatingSignForm f g = ∑ i, (-1) ^ i f i g i`. -/
lemma IsSteep.conjTranspose_mul_signMatrix_mul_apply_of_real {α β : Type} (hl : IsSteep l B e)
    {A : Matrix n α ℂ} {A' : Matrix n β ℂ} {a : α} {b : β} {f g : Fin L → ℝ}
    (hA_inl : ∀ x : X, A (e (Sum.inl x)) a = 0)
    (hA_inr : ∀ i : Fin L, A (e (Sum.inr i)) a = (f i : ℂ))
    (hA'_inr : ∀ i : Fin L, A' (e (Sum.inr i)) b = (g i : ℂ)) :
    (Aᴴ * signMatrix ε * A') a b = (alternatingSignForm f g : ℂ) := by
  rw [hl.conjTranspose_mul_signMatrix_mul_apply]
  simp [alternatingSignForm, hA_inl, hA_inr, hA'_inr]

/-- Let `l` be steep, so that the signs `ε` are `+1` on `X` and `+, -, …` on `Fin L`, let the
decreasing nodes `μ` lie below the increasing nodes `μ'`, and let `L = L' + 2 d + 1`. For the form
with the matrix `signMatrix ε = diag ε`, the products of the vectors `[t ^ a q]`, `a ≤ d`, vanish,
except that `[t ^ d q]` has the norm `(-1) ^ L'`. -/
lemma IsSteep.gram_positionVec (hl : IsSteep l B e) (h : AreOppositeNodes μ μ')
    (hL : L = L' + 2 * d + 1) (a b : Fin (d + 1)) :
    ((positionVec e μ μ' d)ᴴ * signMatrix ε * positionVec e μ μ' d) a b =
      if a.val + b.val = 2 * d then (-1) ^ L' else 0 := by
  have h_real : ((positionVec e μ μ' d)ᴴ * signMatrix ε * positionVec e μ μ' d) a b =
      (alternatingSignForm (polyVec μ μ' (Polynomial.X ^ a.val * nodal univ μ'))
        (polyVec μ μ' (Polynomial.X ^ b.val * nodal univ μ')) : ℂ) :=
    hl.conjTranspose_mul_signMatrix_mul_apply_of_real (positionVec_apply_inl · a)
      (positionVec_apply_inr · a) (positionVec_apply_inr · b)
  rw [h_real, h.alternatingSignForm_polyVec_X_pow_mul_X_pow_mul hL (by lia)]
  simp [apply_ite Complex.ofReal]

omit [Fintype m] [DecidableEq m] in
/-- If `l` is steep, the nodes are opposite and `L = L' + 2 d + 1`, the columns outside `X` of
`positionIsometry`, which are the scaled `[q_j] = polyVec μ μ' (q / (t - μ' j))`, are orthogonal
with the norms `+1, -1, …` for the form with the matrix `signMatrix ε`. -/
lemma IsSteep.gram_positionIsometry_inr [DecidableEq X]
    (hl : IsSteep l B e) (h : AreOppositeNodes μ μ') (hL : L = L' + 2 * d + 1) (j j' : Fin L') :
    ((positionIsometry e e' μ μ')ᴴ * signMatrix ε * positionIsometry e e' μ μ')
      (e' (Sum.inr j)) (e' (Sum.inr j')) = if j = j' then (-1) ^ j.val else 0 := by
  let w (j : Fin L') : Fin L → ℝ := polyVec μ μ' (nodal (univ.erase j) μ')
  let s : Fin L' → ℝ := isometryScale μ μ'
  have h_real : ((positionIsometry e e' μ μ')ᴴ * signMatrix ε * positionIsometry e e' μ μ')
      (e' (Sum.inr j)) (e' (Sum.inr j')) =
        (alternatingSignForm (fun i : Fin L ↦ s j * w j i) (fun i : Fin L ↦ s j' * w j' i) : ℂ) :=
    hl.conjTranspose_mul_signMatrix_mul_apply_of_real (positionIsometry_apply_inl_inr · j)
      (positionIsometry_apply_inr_inr · j) (positionIsometry_apply_inr_inr · j')
  rw [h_real, alternatingSignForm_const_mul_left, alternatingSignForm_const_mul_right, ← mul_assoc,
    h.isometryScale_mul_alternatingSignForm hL]
  simp [apply_ite Complex.ofReal]

/-- Let `l` be steep with respect to `B` and `e` (`IsSteep l B e`): the signs `ε` are `+1` on `X`,
where the weight of the lowest `K`-type is `0`, and `+, -, …` on `Fin L`, where that weight
decreases strictly in `[-3 B, -B]`. Let the signs `η` be `+1` on `X` and `+, -, …` on `Fin L'`,
where `L = L' + 2 d + 1`. Let the decreasing nodes `μ`, the roots of the monic polynomial `p`, lie
below the increasing nodes `μ'`, the roots of the monic polynomial `q`. For a polynomial `F` let
`[F] = polyVec μ μ' F` be the real vector with the entries `F (μ i) |p' (μ i) q (μ i)| ^ (-1 / 2)`.
The columns of `positionVec` are the vectors `[t ^ a q]`, `a ≤ d`, extended by `0` on `X`. The
matrix `i₀ = positionIsometry e e' μ μ'` is `1` on `ℂ^X`, and its column of index `e' (Sum.inr j)`
is `|p (μ' j) / q' (μ' j)| ^ (1 / 2)` times `[q / (t - μ' j)]`. These form a position of `U(η)` in
`U(ε)`: the ranks differ by `2 d + 1`, the vectors are independent with vanishing products except
that the last has norm `±1`, and `i₀` is an isometry into their orthogonal complement. -/
lemma IsSteep.isPosition [DecidableEq X]
    (hl : IsSteep l B e) (h : AreOppositeNodes μ μ') (hL : L = L' + 2 * d + 1)
    (h_pos : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (h_alt : ∀ j : Fin L', η (e' (Sum.inr j)) = (-1) ^ j.val) :
    IsPosition ε η d (positionVec e μ μ' d) (positionIsometry e e' μ μ') where
  card_eq := by
    simp [← Fintype.card_congr e, ← Fintype.card_congr e', hL, add_assoc]
  independent := h.linearIndependent_positionVec (by lia)
  gram_eq_zero a b hab := by
    have h_ne : a.val + b.val ≠ 2 * d := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_last] at hab
      lia
    rw [hl.gram_positionVec h hL, ite_eq_right h_ne]
  gram_last_eq_sign := by
    simpa [hl.gram_positionVec h hL, two_mul] using neg_one_pow_eq_or ℂ L'
  isometry := by
    ext j j'
    obtain ⟨x | j, rfl⟩ := e'.surjective j
    · rw [hl.conjTranspose_mul_signMatrix_mul_apply]
      obtain ⟨x' | j', rfl⟩ := e'.surjective j' <;>
        simp [positionIsometry_apply_inl, positionIsometry_apply_inl_inr, signMatrix,
          diagonal_apply, h_pos, eq_comm]
    · obtain ⟨x' | j', rfl⟩ := e'.surjective j'
      · rw [hl.conjTranspose_mul_signMatrix_mul_apply]
        simp [positionIsometry_apply_inl, positionIsometry_apply_inl_inr, signMatrix]
      · rw [hl.gram_positionIsometry_inr h hL]
        simp [signMatrix, diagonal_apply, h_alt]
  orthogonal := by
    ext j a
    obtain ⟨x | j, rfl⟩ := e'.surjective j
    · simp [hl.conjTranspose_mul_signMatrix_mul_apply, positionIsometry_apply_inl,
        positionVec_apply_inl]
    · have h_real : ((positionIsometry e e' μ μ')ᴴ * signMatrix ε * positionVec e μ μ' d)
          (e' (Sum.inr j)) a = (alternatingSignForm
            (fun i : Fin L ↦ isometryScale μ μ' j * polyVec μ μ' (nodal (univ.erase j) μ') i)
            (polyVec μ μ' (Polynomial.X ^ a.val * nodal univ μ')) : ℂ) :=
        hl.conjTranspose_mul_signMatrix_mul_apply_of_real (positionIsometry_apply_inl_inr · j)
          (positionIsometry_apply_inr_inr · j) (positionVec_apply_inr · a)
      rw [h_real, alternatingSignForm_const_mul_left,
        h.alternatingSignForm_polyVec_erase_X_pow_mul hL j (by lia)]
      simp

omit [Fintype X] in
/-- If the weight of the lowest `K`-type of `l` (`l.lowestKType`) is `μ` on `Fin L`, its diagonal
matrix `intDiagonal l.lowestKType` sends each of the first `d` columns `v_{a + 1} = [t ^ a q]` of
`positionVec` to the next column, as `μ [F] = [t F]`; `initCols` keeps these first `d` columns. -/
lemma intDiagonal_mul_positionVec (hμ : ∀ i : Fin L, (l.lowestKType (e (Sum.inr i)) : ℝ) = μ i) :
    intDiagonal l.lowestKType * initCols (positionVec e μ μ' d) =
      (positionVec e μ μ' d).submatrix id Fin.succ := by
  ext i a
  obtain ⟨x | i, rfl⟩ := e.surjective i
  · simp [initCols, positionVec_apply_inl]
  · have hi : (l.lowestKType (e (Sum.inr i)) : ℂ) = μ i := mod_cast hμ i
    simp [initCols, hi, positionVec_apply_inr, ← Complex.ofReal_mul, mul_polyVec, pow_succ',
      mul_assoc]

variable [DecidableEq X]

/-- In a position `(v, i₀)` of `U(η)` in `U(ε)`, if `M i₀ = i₀ M'` modulo the span of the columns of
`v`, then `i₀† M i₀ = M'`. -/
lemma IsPosition.formAdjoint_mul_mul_eq {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}
    (h : IsPosition ε η d v i₀) {M : Matrix n n ℂ} {M' : Matrix m m ℂ}
    {C : Matrix (Fin (d + 1)) m ℂ} (hC : M * i₀ = i₀ * M' + v * C) :
    formAdjoint ε η i₀ * M * i₀ = M' :=
  calc
    formAdjoint ε η i₀ * M * i₀
        = signMatrix η * (i₀ᴴ * signMatrix ε * i₀) * M' +
          signMatrix η * (i₀ᴴ * signMatrix ε * v) * C := by
      simp only [formAdjoint, Matrix.mul_assoc, hC, Matrix.mul_add]
    _ = M' := by simp [h.isometry, h.orthogonal, signMatrix_mul_self]

/-- **The stationary position.** Let `l` be steep for `(X, L, B)` with `B ≥ 1`: on `X` the signs `ε`
are `+1` and the weight `μ` of its lowest `K`-type is `0`, and on the other `L` coordinates the
signs are `+, -, …` and `μ` decreases strictly in `[-3 B, -B]`. Let the weight `μ'` of the lowest
`K`-type of `k` vanish on `X`, where the signs `η` are `+1`, and increase strictly in `[0, B']` on
the other `L'` coordinates, where the signs are `+, -, …`. Let `B' ≥ 0` and `L = L' + 2 d + 1`. Then
there is a stationary position `(v, i₀)` with `j₀ = d + 1` vectors. Moreover `v_{j₀}` has the norm
`(-1) ^ L'`, and the entries of the `v_j`, of `i₀` and of `μ ^ a v₁` for `a ≤ 2 d` have modulus at
most `(3 B + B') ^ L`. -/
theorem IsSteep.exists_isStationary {l : HCParam ε} {k : HCParam η} {L L' d : ℕ}
    {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m} {B B' : ℝ} (hl : IsSteep l B e) (hB : 1 ≤ B)
    (hL : L = L' + 2 * d + 1) (hX_sign : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (hX_zero : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_alt : ∀ j : Fin L', η (e' (Sum.inr j)) = (-1) ^ j.val)
    (h_mono : StrictMono fun j : Fin L' ↦ k.lowestKType (e' (Sum.inr j))) (hB' : 0 ≤ B')
    (h_mem : ∀ j : Fin L', (k.lowestKType (e' (Sum.inr j)) : ℝ) ∈ Set.Icc 0 B') :
    ∃ (v : Matrix n (Fin (d + 1)) ℂ) (i₀ : Matrix n m ℂ),
      IsStationary l k e e' d v i₀ ∧
      (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) = (-1) ^ L' ∧
      (∀ (i : n) (a : Fin (d + 1)), ‖v i a‖ ≤ (3 * B + B') ^ L) ∧
      (∀ (i : n) (j : m), ‖i₀ i j‖ ≤ (3 * B + B') ^ L) ∧
      ∀ a : ℕ, a ≤ 2 * d → ∀ i : n,
        ‖(intDiagonal l.lowestKType ^ a *ᵥ v.col 0) i‖ ≤ (3 * B + B') ^ L := by
  let μ (i : Fin L) : ℝ := l.lowestKType (e (Sum.inr i))
  let μ' (j : Fin L') : ℝ := k.lowestKType (e' (Sum.inr j))
  have hμ (i : Fin L) : -3 * B ≤ μ i ∧ μ i ≤ -B := Set.mem_Icc.1 (hl.weight_mem i)
  have hμ' (j : Fin L') : 0 ≤ μ' j ∧ μ' j ≤ B' := Set.mem_Icc.1 (h_mem j)
  have h_opposite : AreOppositeNodes μ μ' :=
    { strictAnti := Int.cast_strictMono.comp_strictAnti hl.weight_strictAnti
      strictMono := Int.cast_strictMono.comp h_mono
      lt i j := by linarith [hμ i, hμ' j] }
  -- The roots of `p q` are distinct integers, so they differ by at least `1`.
  have h_one_le {a b : ℤ} (hab : a ≠ b) : 1 ≤ |(a : ℝ) - b| :=
    mod_cast Int.one_le_abs (sub_ne_zero.2 hab)
  have h_separated : AreSeparatedNodes μ μ' (3 * B + B') :=
    { one_le := by linarith
      pairwise_left i j hij := h_one_le (hl.weight_strictAnti.injective.ne hij)
      pairwise_right i j hij := h_one_le (h_mono.injective.ne hij)
      one_le_abs_sub i j := h_one_le (Int.cast_lt.1 (h_opposite.lt i j)).ne
      abs_sub_le i j := abs_le.2 ⟨by linarith [hμ i, hμ' j], by linarith [hμ i, hμ' j]⟩
      abs_le i := abs_le.2 ⟨by linarith [hμ i], by linarith [hμ i]⟩ }
  let v : Matrix n (Fin (d + 1)) ℂ := positionVec e μ μ' d
  let i₀ : Matrix n m ℂ := positionIsometry e e' μ μ'
  have h_position : IsPosition ε η d v i₀ := hl.isPosition h_opposite hL hX_sign h_alt
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin (d + 1)) m ℂ,
      intDiagonal l.lowestKType * i₀ = i₀ * intDiagonal k.lowestKType + v * C :=
    exists_intDiagonal_mul_positionIsometry hl.weight_eq_zero hX_zero (fun i ↦ rfl) fun j ↦ rfl
  have h_stationary : IsStationary l k e e' d v i₀ :=
    { h_position with
      shift := intDiagonal_mul_positionVec fun i ↦ rfl
      adjoint_weight_mul_eq := h_position.formAdjoint_mul_mul_eq hC
      apply_inl := positionIsometry_apply_inl }
  refine ⟨v, i₀, h_stationary, ?_, h_separated.norm_positionVec_le hL,
    h_separated.norm_positionIsometry_le hL,
    fun a ha ↦ h_separated.norm_pow_mulVec_positionVec_le hL (fun i ↦ rfl) ha⟩
  rw [hl.gram_positionVec h_opposite hL, Fin.val_last, ite_eq_left (two_mul d).symm]

end Matrices

end New.DiscreteSeries

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.CrystallineCocycles
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Set.Finite end GRHReadable.Set.Finite
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystalline cocycles and the defect of a crystalline lattice at a place above ℓ

This file gives local estimates at a place above ℓ for the module `New.Period.crysCocycles` of
crystalline cocycles of a Galois lattice `L` over a coefficient ring `O`. Throughout, the instance
`OverGp Γ ℓ` gives a homomorphism j from `Γ` to G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ) with open image.
`New.CoeffRing.normLength` normalises lengths so that `O / ℓ` has length `1`. For a crystalline
lattice, the defect `New.Lift.dualDefect` for a class of lattices is the length of the cocycles
modulo those in the annihilator `New.Lift.cupOrthogonal` of the lattices in the class. This file
computes the rank of the crystalline cocycles and bounds the normalised defect of a lattice whose
jumps lie in windows, under the size conditions `New.Selmer.CrystallineSizes`.

## Main definitions and results

* `New.Selmer.finrank_crysCocycles_eq_add_neg_jumps`: the rank is `rank L` plus the number of
  negative Hodge–Tate jumps at the embeddings that belong to the place.
* `New.Selmer.normLength_dualDefect_le_of_hasCupExponent`: if a power ℓ^k carries the cocycles into
  the annihilator of a class of lattices, as `New.Lift.HasCupExponent` says, then the defect is
  bounded in terms of k.
* `New.Selmer.normLength_dualDefect_le_of_crystallineSizes`: the defect is bounded in terms of the
  crystalline loss `New.Selmer.crystallineLoss`, uniformly in `ℓ`.

Notions from other files:
* `New.Lift.GalLattice`: A finite free O-module with a compatible ℤ_ℓ-module structure, together
  with an O-linear representation of the group Γ on it.
* `New.Period.IsPotentiallyCrystalline`: for a representation on T and the crystalline period ring
  B, the elements of B⊗T fixed by all g with j(g) near 1 span B⊗T over B.
* `New.Period.crysCocycles`: Z_f(T), the module, over the coefficient ring, of maps c: Γ → T such
  that some y in B⊗T has 1⊗c(g) = gy − y for all g.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over ℚ̄_ℓ (zero
  if infinite) of the space `New.Period.hodgeTateMaps`.

## Relation to the literature

See `New.Congruences.LocalLoss.CrystallineDefect` for related work.
-/

/-!
## Rank of crystalline cocycles and a length bound

`New.Period.HasJumps ρ γ J` says that `J` is the multiset of jumps at the coefficient embedding `γ`.
-/

namespace New.Selmer

export Lift (InClass)

open _root_.GRHReadable.New.Lift _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.crysCocycles _root_.Module _root_.GRHReadable.Set _root_.Set _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.DFunLike _root_.Submodule _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.GRHReadable.Set.Finite _root_.Set.Finite _root_.GRHReadable.TensorProduct _root_.TensorProduct

end New.Selmer

/-!
## The defect of a crystalline lattice with jumps in a window

`New.Lift.FitsWindows η ε b W U` says that the jump set `U` lies in the union of the low window
`[-η, η]` and the far window `ε [b, b + W]`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Lattices.Colength
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Colength of modules, and endomorphisms surjective up to a bounded colength

A substitute for the colength of one module in another, and the bookkeeping of such colengths under
images, preimages, sums of submodules and products of endomorphisms.

* `New.ColengthDvd`: every finite family in `M` is carried into `N` by a square matrix whose
  determinant divides `z`; read it as "the colength of `N` in `M` divides `z`" or, over a valuation
  ring, "`N` has colength at most `v(z)` in `M`". `N ≤ M` is not required.
* `New.ColengthDvd.comap`, `New.ColengthDvd.map`, `New.ColengthDvd.trans`, `New.ColengthDvd.comp`:
  it passes along linear maps, and the bounds multiply along chains and compositions.
* `New.IsOntoUpToColength`, `New.IsOntoUpToColength.prod`: endomorphisms that keep `M` and are onto
  modulo `p ^ n` up to a colength dividing `p ^ l` with `l ≤ c`; the bounds `c` add under products.
* `New.ColengthDvd.of_det_dvd`: over a valuation domain the image of a square matrix `A` has
  colength dividing every multiple of `det A`, by the Smith normal form.
* `New.ColengthDvd.relLength_le`, `New.IsOntoUpToColength.exists_relLength_le`: over a discrete
  valuation ring `New.ColengthDvd` bounds a length.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.Pointwise _root_.Module _root_.Matrix.Module

variable {O U V ι : Type*} [CommRing O] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
  {M N P : Submodule O V} {M' N' : Submodule O U} {z z' a : O}

/-! ### Endomorphisms that are onto up to a bounded colength -/

/-- The bounds on exponents add under products. Here `IsOntoUpToColength z M s y c` says that the
endomorphism `y` keeps the submodule `M` and that, for some natural number `j ≤ c`, every finite
family in `M` is carried into `y (M) + z ^ s • M` by a square matrix whose determinant divides
`z ^ j`. If each `T l`, `l` in the list `L`, satisfies this with bound `t l`, then the product of
the `T l` satisfies it with bound the sum of the `t l`. -/
lemma IsOntoUpToColength.prod {s : ℕ} {T : ι → End O V} {t : ι → ℝ} (L : List ι)
    (hT : ∀ l ∈ L, IsOntoUpToColength z M s (T l) (t l)) :
    IsOntoUpToColength z M s (L.map T).prod (L.map t).sum := by
  induction L with
  | nil => simp [IsOntoUpToColength, End.one_eq_id]
  | cons a L ih =>
    -- The product `T a ∘ ∏ L` keeps `M`, and the bounds multiply by `ColengthDvd.comp`.
    obtain ⟨ha_map, i, hi, ha⟩ := hT a List.mem_cons_self
    obtain ⟨hL_map, j, hj, hL⟩ := ih fun l hl ↦ hT l (List.mem_cons_of_mem a hl)
    rw [IsOntoUpToColength, List.map_cons, List.prod_cons, End.mul_eq_comp, map_comp]
    refine ⟨by grw [hL_map, ha_map], i + j, by simpa using add_le_add hi hj, ?_⟩
    simpa [pow_add] using ColengthDvd.comp ha_map ha hL

/-! ### The image of a square matrix over a valuation domain -/

/-! ### Comparison with lengths -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel systems at a real place: length and norm bounds, lattice basis, discriminant

The file sets up the objects that connect the analysis at one real place with the filling argument.
`New.Shape.G₁` is the unitary group of a hermitian form made of ϱ hyperbolic planes, a positive
space X₀ with basis κ and a vector z with h(z, z) = −1. The frame is (e₁, …, e_ϱ, z). The Bessel
subgroup `New.Shape.Form.besselS` is generated by the unipotent group 𝖴 = `New.Shape.Form.besselU`
and by `New.Shape.Form.besselH` = U(X₀). `New.frameVector y a` is the image under `y⁻¹` of the
`a`-th frame vector. The file first proves elementary bounds on the length `New.besselLength y`, the
infimum of `‖s * y‖ + 1` over `s` in `besselS`. It then defines the lattice basis, the discriminant
𝗀 and the link, and the structure `New.BesselSystem` listing what is used of a Bessel function W and
its cut W♭. Norms on G₁ are those of the Euclidean norm for which the basis e_a, x_i, z, e*_a is
orthonormal. The frame has n = ϱ + 1 vectors.

## Main definitions and results

* `New.norm_add_one_le_of_mem_frameBox`: `‖y‖` is bounded by the lengths of `y⁻¹ e_a`, `y⁻¹ z` and
  `y⁻¹ e*_a`.
* `New.orthoFrame`, `New.gramSchmidtMatrix`: Gram–Schmidt for the frame. The orthogonal vectors are
  left invariant under `besselS` (`New.orthoFrame_besselS_mul`), and the Bessel length bounds their
  lengths on both sides (`New.norm_orthoFrame_mem_Icc`). The triangular matrix depends continuously
  on the point (`New.continuous_gramSchmidtMatrix`).
* `New.besselLength_le_of_norm_orthoFrame`: conversely, these lengths bound `besselLength y`; the
  proof corrects `y` on the left until the first bound applies. `New.besselLength_le_of_dual` is the
  case of a frame with a bounded triangular dual system.
* `New.besselLatticeBasis`: the basis of the lattice, in which `x_{k₀}` is replaced by
  `v = x_{k₀} / p̄ + z / N`. `New.gram_besselLatticeBasis` gives its Gram matrix, with middle block
  `New.latticeMiddleGram`.
* `New.frameDisc`: the quantity `|D_{ϱ+1}|² - N² |D_ϱ|²` in the leading minors `New.leadingMinor`,
  written `𝗀`. Up to sign it is the Gram determinant of the frame and its image under an isometry
  (`New.det_gram_framePair`).
* `New.IsCutPair`: the L² bounds of W and W♭, the support of W♭, and decay below a common integrable
  majorant (`New.IsDecayMajorant`).

Notions from other files:
* `New.Shape.besselFrame`: The indices of the frame (e₁, …, e_ϱ, z) among the basis indices.
* `New.Shape.middleGram`: for a scalar N, the diagonal matrix on κ plus one point, with entries 1 on
  κ and −N at the extra point.

## Relation to the literature

References on Bessel functions and kernels are in `New.Spanning.Bessel.FillingData`; references on
the decay of discrete series coefficients are in `New.Spanning.Bessel.CutTailBound`.
-/

noncomputable section

/-!
## Frame vectors and the Bessel length

Norms of matrices are `L²` operator norms.
-/

/-!
## Norm bounds from a frame and its dual frame

* `New.realFrameGram_eq_inner`, `New.realFrameGram_mul_of_mem_besselFixer`,
  `New.realFrameGram_eq_frameMatrix_mul`, `New.norm_realFrameGram_le_mul`: the Gram matrix
  `New.realFrameGram` as products of moved frames, its behaviour under `New.Shape.Form.besselU`
  and `New.Shape.Form.besselFixer`, and a bound on its entries.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.RealPlace _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Finset _root_.Finset _root_.WithLp _root_.GRHReadable.Subgroup _root_.Subgroup _root_.CStarRing _root_.InnerProductSpace

variable {𝔰 : Shape} (γ y : 𝔰.G₁) (a b : Fin (𝔰.ϱ + 1)) {M : ℝ}

attribute [local simp] _root_.GRHReadable.New.norm_J₁
/-- Let `1 ≤ M` and let `y` in `𝔰.G₁` be such that (a) `y` lies in `frameBox M`, that is, the
vectors y⁻¹ e_a and y⁻¹ z have length at most `M`, and (b) the vectors y⁻¹ e*_a, the columns of y⁻¹
at the indices `eStar a`, have length at most `M`. Then `‖y‖ + 1 ≤ 8 (ϱ + 1) M`. -/
theorem norm_add_one_le_of_mem_frameBox (h_box : y ∈ frameBox M) (hM_one : 1 ≤ M)
    (h_dual : ∀ a : Fin 𝔰.ϱ, ‖toLp 2 fun i : 𝔰.BesselIndex ↦ y⁻¹.val i (eStar a)‖ ≤ M) :
    ‖y.val.val‖ + 1 ≤ 8 * (𝔰.ϱ + 1) * M := by
  -- The Euclidean product is the form plus `1 - J`, twice the projection on the span of the
  -- negative vectors `z` and `e_a - e*_a`. With `A = y⁻¹`, `A J A⋆ = J` then gives
  -- `‖A‖ ^ 2 ≤ 1 + ‖A (1 - J)‖ * ‖A‖`, and `1 ≤ ‖A‖ = ‖y‖`.
  set A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := y⁻¹.val.val with hA
  have h_inv : y.val.val = 𝔰.J₁ * star A * 𝔰.J₁ := by
    simpa [A, star_eq_conjTranspose] using U.coe_inv IsHermitianInvolution.mul_self y⁻¹
  have h_form : A * (𝔰.J₁ * star A) = 𝔰.J₁ := calc
    _ = A * y.val.val * 𝔰.J₁ := by simp [h_inv, mul_assoc, IsHermitianInvolution.mul_self]
    _ = 𝔰.J₁ := by simp [A]
  have h_one : 1 ≤ ‖A‖ := U.one_le_norm _
  -- The columns of `1 - J` are `0`, `2 z` and `± (e_a - e*_a)`.
  have h_cols : ‖A * (1 - 𝔰.J₁)‖ ≤ (4 * 𝔰.ϱ + 2) * M := by
    obtain ⟨h_frame, h_last⟩ :
        (∀ a : Fin 𝔰.ϱ, ‖toLp 2 (A · (.inl a))‖ ≤ M) ∧ ‖toLp 2 (A · 𝔰.z)‖ ≤ M := by
      simpa [A, frameBox, frameVector, Fin.forall_fin_succ'] using h_box
    grw [mul_sub, mul_one, ← norm_sum_rankOne_col, norm_sum_le]
    suffices ∑ a : Fin 𝔰.ϱ, ‖toLp 2 (A · (.inl a)) - toLp 2 (A · (eStar a))‖ +
        (‖toLp 2 (A · 𝔰.z) + toLp 2 (A · 𝔰.z)‖ +
          ∑ a : Fin 𝔰.ϱ, ‖toLp 2 (A · (eStar a)) - toLp 2 (A · (.inl a))‖) ≤
        (4 * 𝔰.ϱ + 2) * M by
      simpa [↓norm_rankOne, splitGram, middleGram, mul_apply, one_apply, ← Pi.sub_def, ← Pi.neg_def]
    grw [norm_sub_le, norm_sub_le, norm_add_le, h_frame, h_frame, h_dual, h_dual, h_last]
    simp
    linarith
  have h_sq : ‖A‖ * ‖A‖ ≤ (1 + (4 * 𝔰.ϱ + 2) * M) * ‖A‖ := calc
    _ = ‖𝔰.J₁ + A * (1 - 𝔰.J₁) * star A‖ := by
      simp [← norm_self_mul_star, mul_sub, sub_mul, mul_assoc, h_form]
    _ ≤ 1 + ‖A * (1 - 𝔰.J₁)‖ * ‖A‖ := by
      grw [norm_add_le, norm_J₁, norm_mul_le, norm_star]
    _ ≤ (1 + (4 * 𝔰.ϱ + 2) * M) * ‖A‖ := by nlinarith
  -- Cancel `‖A‖`; then `1 + (4 ϱ + 2) M + 1 ≤ 8 (ϱ + 1) M` as `M ≥ 1`.
  grw [← U.norm_inv, ← hA,
    le_of_mul_le_mul_right h_sq (by linarith)]
  nlinarith

/-! ### Gram–Schmidt for the frame -/

/-- If `1 ≤ M` and the vectors `orthoFrame y a` have Euclidean length between `M⁻¹` and `M`, then
`besselLength y ≤ 8 (ϱ + 1) M`. -/
theorem besselLength_le_of_norm_orthoFrame (y : 𝔰.G₁) {M : ℝ} (hM : 1 ≤ M)
    (h_len : ∀ a : Fin (𝔰.ϱ + 1), ‖orthoFrame y a‖ ∈ Set.Icc M⁻¹ M) :
    besselLength y ≤ 8 * (𝔰.ϱ + 1) * M := by
  -- Make the frame orthogonal by some `u` in `besselU`, with vectors `f a`. The dual frame
  -- `J (f a) / ‖f a‖ ^ 2` is the image of `(e*_a)` under `(u * y)⁻¹ * unipotentOf q` for some `q`,
  -- so `norm_add_one_le_of_mem_frameBox` bounds `(unipotentOf q)⁻¹ * u * y`.
  obtain ⟨u, hu, -, h_frame⟩ : ∃ u ∈ besselU,
      frameMatrix u = gramSchmidtMatrix y ∧ frameVector (u * y) = orthoFrame y :=
    exists_frameVector_mul_eq_orthoFrame y
  have h_orth {a b : Fin (𝔰.ϱ + 1)} (hab : a ≠ b) : ⟪orthoFrame y a, orthoFrame y b⟫_ℂ = 0 :=
    inner_orthoFrame_eq_zero_of_ne y hab
  generalize orthoFrame y = f at h_frame h_orth h_len
  have hM_pos : 0 < M := one_pos.trans_le hM
  have h_pos (a : Fin (𝔰.ϱ + 1)) : 0 < ‖f a‖ := (inv_pos.2 hM_pos).trans_le (h_len a).1
  -- The vectors `J (v a)` are isotropic and dual to the frame `f`.
  let v (a : Fin 𝔰.ϱ) : EuclideanSpace ℂ 𝔰.BesselIndex :=
    ‖f a.castSucc‖⁻¹ ^ 2 • f a.castSucc
  have hv_dual (a : Fin (𝔰.ϱ + 1)) (b : Fin 𝔰.ϱ) :
      ⟪frameVector (u * y) a, v b⟫_ℂ = if a = b.castSucc then 1 else 0 := by
    split_ifs with hab <;> simp [v, h_frame, hab, h_orth, norm_pos_iff.1 (h_pos _)]
  have hv_iso (a b : Fin 𝔰.ϱ) : ⟪v b, toEuclideanLin 𝔰.J₁ (v a)⟫_ℂ = 0 := by
    -- the `f a` are the image of the frame under an isometry, and the `e_a` span an isotropic space
    have h_zero : realFrameGram (1 : 𝔰.G₁) b.castSucc a.castSucc = 0 := by simp [frameGram]
    have h_iso : ⟪f b.castSucc, toEuclideanLin 𝔰.J₁ (f a.castSucc)⟫_ℂ = 0 := by
      simpa [realFrameGram_eq_inner 1 (u * y), h_frame] using h_zero
    simp [v, h_iso]
  -- such a system is the image of `(e*_a)` under `(u * y)⁻¹ * unipotentOf q` for some `q`
  let B : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ := 𝔰.J₁ * (of fun a i ↦ v a i)ᵀ
  have h_dual_cols : ((u * y)⁻¹.val.val * 𝔰.frameCols)ᴴ * 𝔰.J₁ * B = inclMatrix ℂ Fin.castSucc := by
    ext a b
    -- the entry is the product of `frameVector (u * y) a` and `v b`
    simp only [B, Matrix.mul_assoc, mul_mul_eq_of_mul_eq IsHermitianInvolution.mul_self,
      Matrix.one_mul,
      mul_inclMatrix]
    exact (dotProduct_comm ..).trans (hv_dual a b)
  have h_isotropic : Bᴴ * 𝔰.J₁ * B = 0 := by
    ext a b
    simp only [B, Matrix.mul_assoc, mul_mul_eq_of_mul_eq IsHermitianInvolution.mul_self,
      Matrix.one_mul]
    exact (dotProduct_comm ..).trans (inner_eq_zero_symm.1 (hv_iso a b))
  obtain ⟨q, hq⟩ : ∃ q : 𝔰.UnipotentParams,
      ((u * y)⁻¹ * unipotentOf q).val.val * 𝔰.dualCols = B :=
    exists_mul_unipotentOf_dualCols_eq h_dual_cols h_isotropic
  have h_mem : (unipotentOf q)⁻¹ ∈ besselU0 := inv_mem (unipotentOf_mem_besselU0 q)
  have h_box : (unipotentOf q)⁻¹ * (u * y) ∈ frameBox M := fun a ↦ by
    simpa [frameVector_mul_of_mem_besselFixer (mem_besselFixer_of_mem_besselU0 h_mem), h_frame]
      using (h_len a).2
  have h_norm : ‖((unipotentOf q)⁻¹ * (u * y)).val.val‖ + 1 ≤ 8 * (𝔰.ϱ + 1) * M := by
    refine norm_add_one_le_of_mem_frameBox _ h_box hM fun j ↦ ?_
    -- the column is `J (v j)`, of length `‖f j‖⁻¹ ≤ M`
    have h_col (i : 𝔰.BesselIndex) :
        ((u * y)⁻¹ * unipotentOf q).val i (eStar j) = (𝔰.J₁ *ᵥ v j) i := by
      rw [mul_inclMatrix] at hq
      exact congrFun₂ hq i j
    calc
      _ = ‖toLp 2 (𝔰.J₁ *ᵥ v j)‖ := by rw [← funext h_col, _root_.mul_inv_rev, inv_inv]
      _ ≤ ‖𝔰.J₁‖ * ‖v j‖ := l2_opNorm_mulVec _ _
      _ = ‖f j.castSucc‖⁻¹ := by simp [v, norm_smul, field]
      _ ≤ M := inv_le_of_inv_le₀ hM_pos (h_len _).1
  grw [besselLength_le_norm_mul_add_one (mem_partialUnitriangularGroup_of_mem_besselU
    (mul_mem (mem_besselU0_iff.1 h_mem).1 hu)), mul_assoc, h_norm]

/-- A bounded frame with a bounded triangular dual has bounded length. Let h(v, w) = ⟪v, J₁ w⟫ be
the hermitian form with Gram matrix `𝔰.J₁`, made of ϱ hyperbolic planes (e_a, e*_a), a positive
space and a vector z with h(z, z) = −1, and let `y` lie in its unitary group `𝔰.G₁`. Let `1 ≤ M`
and let `V` be a sequence of vectors with: (a) `V 0, …, V ϱ` is the moved frame
`frameVector y` = (y⁻¹ e₁, …, y⁻¹ e_ϱ, y⁻¹ z); (b) `‖V a‖ ≤ M` for `a ≤ 2 ϱ`; (c) `h(V a, V b)` is
`-1` if `a + b = 2 ϱ` and `0` if `a + b < 2 ϱ`. Then `besselLength y`, the infimum of ‖s y‖ + 1
(operator norm) over `s` in the Bessel subgroup `besselS`, is at most `8 (ϱ + 1) M`. -/
theorem besselLength_le_of_dual (hM : 1 ≤ M) (V : ℕ → EuclideanSpace ℂ 𝔰.BesselIndex)
    (hV_frame : ∀ a : Fin (𝔰.ϱ + 1), frameVector y a = V a) (h_len : ∀ a ≤ 2 * 𝔰.ϱ, ‖V a‖ ≤ M)
    (h_dual : ∀ a b : ℕ, a + b ≤ 2 * 𝔰.ϱ →
      ⟪V a, toEuclideanLin 𝔰.J₁ (V b)⟫_ℂ = if a + b = 2 * 𝔰.ϱ then -1 else 0) :
    besselLength y ≤ 8 * (𝔰.ϱ + 1) * M := by
  -- The orthogonal vector `orthoFrame y a` is `V a` plus a combination of the `V b`, `b < a`,
  -- orthogonal to these. So it is not longer than `V a`, and it still pairs to `-1` with
  -- `V (2 ϱ - a)`.
  refine besselLength_le_of_norm_orthoFrame y hM fun a ↦ ⟨?_, ?_⟩
  · obtain ⟨u, hu, -, h_frame⟩ := exists_frameVector_mul_eq_orthoFrame y
    have h_pair : ⟪V (2 * 𝔰.ϱ - a.val), toEuclideanLin 𝔰.J₁ (orthoFrame y a)⟫_ℂ = -1 := by
      -- expand in the frame at `y`: terms after `a` vanish by unitriangularity, earlier by `h_dual`
      rw [← h_frame, frameVector_eq_sum a (inv_mem hu), inv_mul_cancel_left, map_sum, inner_sum,
        sum_eq_single a]
      · simp (disch := omega) [frameMatrix_unitriangular (inv_mem hu) a a le_rfl, hV_frame, h_dual]
      · intro b _ hb
        obtain hba | hab := hb.lt_or_gt
        · simp (disch := omega) [inner_smul_right, hV_frame, h_dual, ite_eq_right]
        · simp [frameMatrix_unitriangular (inv_mem hu) b a hab.le, hab.ne']
      · simp
    rw [inv_le_iff_one_le_mul₀' (one_pos.trans_le hM)]
    calc 1 = ‖⟪V (2 * 𝔰.ϱ - a.val), toEuclideanLin 𝔰.J₁ (orthoFrame y a)⟫_ℂ‖ := by simp [h_pair]
      _ ≤ ‖V (2 * 𝔰.ϱ - a.val)‖ * ‖orthoFrame y a‖ := norm_inner_J₁_le
      _ ≤ M * ‖orthoFrame y a‖ := by grw [h_len _ (by lia)]
  · grw [norm_orthoFrame_le, hV_frame, h_len a (by lia)]

end New

namespace New

/-!
## Lattice basis, Gram matrix, link and the discriminant 𝗀

The space has the basis `e_a`; `x_i`, `z`; `e*_a` (indices `𝔰.BesselIndex`) and the Gram matrix
`T.splitGram`, which pairs `e_a` with `e*_a` and is `T` on the middle block.

* `New.link`: the relation on `X^⊥/X` defined by an isometry, built from the matrix
  `New.linkMatrix`.
-/

/-!
## Bessel systems: cut pairs, Schur bounds and local bounds

* `New.HasLocalBounds`: local bounds, a system of forms (`New.SieveSystem`) whose top form comes
  from `New.besselOrbitalIntegral`.
-/

section BesselSystem

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.Real _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.RealPlace

/-! ### Constants -/

/-! ### The scaled length and the bounds at a real place -/

/-! ### Bessel systems -/

end BesselSystem

end New

end
end GRHReadable
end


