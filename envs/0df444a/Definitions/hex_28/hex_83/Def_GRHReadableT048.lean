-- Prove2me | Definitions.hex_28.hex_83.Def_GRHReadableT048
-- name    : GRHReadableT048
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:17:04.705155+00:00
-- url     : https://prove2.me/theorems/28836bd6-c8f6-52fd-9965-0b921a7101d0
-- title:
--   Definitions bundle GRHReadableT048 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 157 declarations of that development: 41 definitions, 5 inductive types or structures, 1 instance and 110 theorems. The definitions and types are `GRHReadable.New.AreMatched`, `GRHReadable.New.CMLattice.IsInClass`, `GRHReadable.New.CMLattice.galConjugate`, `GRHReadable.New.CMLattice.latticeModule`, `GRHReadable.New.Floors.cellBoost`, `GRHReadable.New.Floors.cellChart`, `GRHReadable.New.Floors.cellDensity`, `GRHReadable.New.QuadField.scaledIdeal`, `GRHReadable.New.RealPlace.actOnCols`, `GRHReadable.New.RealPlace.dualFrameOfGram`, `GRHReadable.New.RealPlace.eichlerScalars`, `GRHReadable.New.RealPlace.eichlerVectors`, `GRHReadable.New.RealPlace.gramDiscReal`, `GRHReadable.New.RealPlace.invCorner`, `GRHReadable.New.RealPlace.oneSubNormSqInvCorner`, `GRHReadable.New.RealPlace.sphereMass`, `GRHReadable.New.RealPlace.splitLast`, `GRHReadable.New.Shape.openCell`, `GRHReadable.New.Space.coordsAt`, `GRHReadable.New.Space.shortBasisConst`, `GRHReadable.New.ThetaFamily`, `GRHReadable.New.ThetaObject`, `GRHReadable.New.ThetaObject.FullLevelStructure`, `GRHReadable.New.ThetaObject.IsPullbackAlong`, `GRHReadable.New.ThetaObject.baseHom`, `GRHReadable.New.ThetaObject.groupScheme`, `GRHReadable.New.ThetaObject.levelPoints`, `GRHReadable.New.ThetaObject.lineBundle`, `GRHReadable.New.ThetaObject.toFamily`, `GRHReadable.New.Variety.CrysPeriodAlgebra`, `GRHReadable.New.Variety.IsPeriodRingPair`, `GRHReadable.New.Variety.PerfectLine.charTwist`, `GRHReadable.New.Variety.PerfectLine.discToTorus`, `GRHReadable.New.Variety.PerfectLine.evalZero`, `GRHReadable.New.Variety.PerfectLine.monoidAlg`, `GRHReadable.New.Variety.crysThickening`, `GRHReadable.New.Variety.integersToPdQuotient`, `GRHReadable.New.Variety.testToPdReduction`, `GRHReadable.New.Variety.toPdReduction`, `GRHReadable.New.frameBox` and 6 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.Basic`, `Lib.Adelic.Reduction.DefiniteClassSums`, `Lib.Adelic.Reduction.FirstMinimumShortBases`, `Lib.CM.ChowlaSelberg`, `Lib.CM.ConjugateCurve`, `Lib.CM.FormalGroup.IntegralParameter`, `Lib.CM.GoodReduction`, `Lib.CM.Integrality.Doubling`, `Lib.CM.Integrality.IntegralSections`, `Lib.CM.Sigma.ThetaSections`, `Lib.ClassField.HeckeL.ContinuationAtOne`, `Lib.Cohomology.ProjectiveLine.PerfectLine`, `Lib.DiscreteSeries.Bessel.Basic`, `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure`, `Lib.DiscreteSeries.Bruhat.ComplexPlace`, `Lib.DiscreteSeries.CuspKernel`, `Lib.General.LinearAlgebra.PartnerAlgebra`, `Lib.General.NumberTheory.LatticeCovolumes`, `Lib.PadicComparison.Crystalline.ComparisonMap`, `Lib.PadicComparison.Primitive.PeriodCoefficients`, `Lib.Shimura.ThetaModuli.PELThetaTori`, `Lib.Shimura.ThetaModuli.ThetaFamilyRigidity`, `New.Spanning.Bessel.Basic`, `New.Spanning.Bessel.GramSection`, `New.Spanning.Bessel.MeanValue`.
--
--   **Imports.** It imports the bundles `GRHReadableT032`, `GRHReadableT034`, `GRHReadableT035` and `GRHReadableT036` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT062`, `GRHReadableT063`, `GRHReadableT064`, `GRHReadableT065`, `GRHReadableT066`, `GRHReadableT067`, `GRHReadableT068`, `GRHReadableT069`, `GRHReadableT070`, `GRHReadableT071`, `GRHReadableT072`, `GRHReadableT073`, `GRHReadableT074` and `GRHReadableT075`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_98.hex_7a.Def_GRHReadableT034
import Definitions.hex_75.hex_d6.Def_GRHReadableT035
import Definitions.hex_8a.hex_df.Def_GRHReadableT036

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.PartnerAlgebra
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rows and columns of integral matrices, primitive matrices and the law of partners

This file develops linear algebra over a subring `O` of a commutative ring `R`, for the local
computations with partner functions. The index set `n` is split by `e : b ⊕ a ≃ n`. For
`k ∈ GL n R`, `New.firstCols e k` is the matrix of the columns `b` of `k`, and
`New.invLastRows e k`, `New.invFirstRows e k` are the matrices of the rows `a` and `b` of `k⁻¹`.

## Main definitions and results

* `New.AreMatched`: two functions `Φ`, `Ψ` supported on the blocks `New.invLastRows e k` and
  `New.firstCols e k` of `k ∈ GL n O`, whose values differ by the factor `χ (det k)`.
* `New.IsPrimitiveMatrix.mul_iff`: for primitive `y`, the matrix `y * x` is primitive exactly if `x`
  is primitive.
* `New.exists_firstCols_eq_mul`: multiplying `firstCols e k` by an element of `GL b O` and
  `invLastRows e k` by an element of `GL a O` gives the blocks of another element of `GL n O`,
  whose determinant is computed.
* `New.IsValuationPair.exists_firstCols_iff`: if `New.IsValuationPair O` holds, the primitive
  matrices are the `firstCols e k` with `k` in `GL n O`.
* `New.AreMatched.lift_of_reduction`: partners over `R` lift along a surjective local homomorphism
  `O → R`; here `O` is a subring of another ring `F`.
* `New.AreMatched.left_mul`, `New.AreMatched.right_mul`: the transformation laws of two partner
  functions.

Notions from other files:
* `New.intGL n O`: the group `GL n O` as a subgroup of `GL n R`.
* `New.IsPrimitiveMatrix O y`: the matrix `y` and some left inverse of it have entries in `O`.
* `New.HasLeftInv X`: the matrix `X` has a left inverse over `R`.
* `New.liftIntegralFn π f`: the function that is `f` at the image under `π` of a matrix over `O`
  and zero at every other matrix.
* `New.IsValuationPair O`: for all `u`, `v` in `R` there is an idempotent `ε` in `O` such that `u`
  and `v` are `O`-multiples of `(1 - ε) u + ε v`.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

/-! ## Invertibility detected after a local ring homomorphism -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function

section Blocks

variable {R a b n : Type} [CommRing R]
  [Fintype n] [DecidableEq n] (O : Subring R) {y : Matrix n b R} (e : b ⊕ a ≃ n) (k : GL n R)

/-! ### Blocks of an invertible matrix and partners -/

/-- The functions `Φ` on `a × n` matrices and `Ψ` on `n × b` matrices are partners for the
multiplicative character `χ` over `O` if `Φ` vanishes off the matrices `invLastRows e k` and `Ψ` off
the matrices `firstCols e k`, for `k` in `GL_n(O)`, and
`Φ (invLastRows e k) = χ (det k) * Ψ (firstCols e k)` for all such `k`. -/
structure AreMatched (χ : MulChar R ℂ) (Φ : Matrix a n R → ℂ) (Ψ : Matrix n b R → ℂ) where
  /-- `Φ` vanishes off the matrices `invLastRows e k`, the rows `a` of `k⁻¹`, for `k` in
  `GL_n(O)`. -/
  supp_left (x : Matrix a n R) : Φ x ≠ 0 → ∃ k ∈ intGL n O, x = invLastRows e k
  /-- `Ψ` vanishes off the matrices `firstCols e k`, the columns `b` of `k`, for `k` in
  `GL_n(O)`. -/
  supp_right (y : Matrix n b R) : Ψ y ≠ 0 → ∃ k ∈ intGL n O, y = firstCols e k
  /-- For `k` in `GL_n(O)` the values of `Φ` and `Ψ` differ by the factor `χ (det k)`. -/
  apply_eq : ∀ k ∈ intGL n O, Φ (invLastRows e k) = χ k.val.det * Ψ (firstCols e k)

variable {O}

/-! ### Left inverses and primitive matrices -/

/-- The rows `b` of `k⁻¹` form a left inverse of the columns `b` of `k`. -/
lemma invFirstRows_mul_firstCols [DecidableEq b] : invFirstRows e k * firstCols e k = 1 := by
  simp [← submatrix_mul, ← ext_iff, Matrix.one_apply]

/-- The rows `a` of the inverse of `invTransposeGL k = (kᵀ)⁻¹` are the transposed columns `a` of
`k`. -/
lemma invLastRows_invTransposeGL :
    invLastRows e (invTransposeGL k) = (firstCols ((Equiv.sumComm a b).trans e) k)ᵀ :=
  rfl

/-- The transposed rows `a` of `k⁻¹` are the columns `a` of `invTransposeGL k = (kᵀ)⁻¹`. -/
lemma transpose_invLastRows :
    (invLastRows e k)ᵀ = firstCols ((Equiv.sumComm a b).trans e) (invTransposeGL k) :=
  rfl

lemma hasLeftInv_invLastRows_transpose [DecidableEq a] : HasLeftInv (invLastRows e k)ᵀ := by
  rw [transpose_invLastRows]
  exact ⟨_, invFirstRows_mul_firstCols _ _⟩

/-- A block of columns of a matrix in `GL n O` is primitive over `O`. -/
lemma isPrimitiveMatrix_firstCols [DecidableEq b] {k : GL n R} (hk : k ∈ intGL n O) :
    IsPrimitiveMatrix O (firstCols e k) :=
  -- `invFirstRows e k` is an integral left inverse.
  ⟨fun i j ↦ (mem_intGL.1 hk).1 i (e (Sum.inl j)), invFirstRows e k,
    fun i j ↦ (mem_intGL.1 hk).2 (e (Sum.inl i)) j, invFirstRows_mul_firstCols e k⟩

/-! ### Columns of a matrix and rows of its inverse -/

/-- A matrix consists of the rows `a` of `k⁻¹` for some `k ∈ GL n O` exactly if its transpose
consists of the columns `a` of some `k ∈ GL n O`. -/
lemma exists_invLastRows_iff_transpose {x : Matrix a n R} :
    (∃ k ∈ intGL n O, x = invLastRows e k) ↔
      ∃ k ∈ intGL n O, xᵀ = firstCols (Equiv.trans (Equiv.sumComm a b) e) k := by
  -- Reparametrise by the involution `invTransposeGL`, which preserves `GL n O`.
  refine invTransposeGL.exists_congr' fun k ↦ ?_
  change invTransposeGL k ∈ intGL n O ∧ x = invLastRows e (invTransposeGL k) ↔ _
  rw [invLastRows_invTransposeGL, invTransposeGL_mem_intGL, ← transpose_inj, transpose_transpose]

/-- The rows `a` of `k⁻¹` kill the columns `b` of `k`. -/
lemma invLastRows_mul_firstCols : invLastRows e k * firstCols e k = 0 := by
  simp [← submatrix_mul, ← ext_iff]

variable [Fintype a] [Fintype b]

/-- Complete the rows `invLastRows e k` by rows `s` to a square matrix. Its determinant times
`det k` is the determinant of `s * firstCols e k`. -/
lemma det_fromRows_invLastRows [DecidableEq a] [DecidableEq b] (s : Matrix b n R) :
    ((fromRows s (invLastRows e k)).submatrix e.symm id).det * k.val.det =
      (s * firstCols e k).det := by
  -- In the blocks given by `e`, the product with `k` is upper triangular with diagonal blocks
  -- `s * firstCols e k` and `1`, since the rows `invLastRows e k` are rows of `k⁻¹`.
  let lastCols : Matrix n a R := k.val.submatrix id (e ∘ Sum.inr)
  have h_one : invLastRows e k * lastCols = 1 := by
    simp [lastCols, ← submatrix_mul, ← ext_iff, Matrix.one_apply]
  have h_blocks : ((fromRows s (invLastRows e k)).submatrix e.symm id * k.val).submatrix e e =
      fromBlocks (s * firstCols e k) (s * lastCols) 0 1 := by
    have h_cols : k.val.submatrix id e = fromCols (firstCols e k) lastCols := by
      ext i (j | j) <;> rfl
    simp [submatrix_mul _ _ e id e bijective_id, h_cols,
      invLastRows_mul_firstCols, h_one]
  rw [← det_mul, ← det_submatrix_equiv_self e, h_blocks, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- A matrix `y` that is killed by `invLastRows e k` is a combination of the columns
`firstCols e k`, with coefficients `invFirstRows e k * y`. -/
lemma firstCols_mul_invFirstRows_mul (h_kill : invLastRows e k * y = 0) :
    firstCols e k * (invFirstRows e k * y) = y := by
  let lastCols : Matrix n a R := k.val.submatrix id (e ∘ Sum.inr)
  -- Cut the product `k * k⁻¹ = 1` along `e`.
  have h_sum : firstCols e k * invFirstRows e k + lastCols * invLastRows e k = 1 := by
    rw [← k.mul_inv]
    ext i j
    simp [lastCols, mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
  simpa [Matrix.add_mul, Matrix.mul_assoc, h_kill] using congrArg (· * y) h_sum

variable [DecidableEq a] [DecidableEq b]

/-- For `g ∈ GL b O`, `f ∈ GL a O` and `k ∈ GL n O`, the matrices `firstCols e k * g` and
`f * invLastRows e k` come from one `j ∈ GL n O`, with `det j * det f = det k * det g`. -/
lemma exists_firstCols_eq_mul (O : Subring R) (g : GL b R) (hg : g ∈ intGL b O) (f : GL a R)
    (hf : f ∈ intGL a O) (hk : k ∈ intGL n O) :
    ∃ j ∈ intGL n O,
      firstCols e j = firstCols e k * g.val ∧
      invLastRows e j = f.val * invLastRows e k ∧
      j.val.det * f.val.det = k.val.det * g.val.det := by
  -- Multiply `k` on the right by the block diagonal matrix `d` with blocks `g` and `f⁻¹`.
  let d : GL n R := reindexGL e (blockGL (g, f⁻¹))
  have hd : d ∈ intGL n O := by simp_all [d, mem_intGL, reindex_equiv e, ← map_inv]
  refine ⟨k * d, mul_mem hk hd, ?_, ?_, by simp [d, mul_assoc, Ring.inverse_mul_cancel]⟩ <;>
    simp [d, mul_apply, reindex_equiv e, ← map_inv, ← ext_iff]

/-- The set of the matrices `invLastRows e k` (rows `a` of `k⁻¹`) with `k ∈ GL n O` is stable under
left multiplication by `GL a O`. -/
lemma exists_mul_eq_invLastRows_iff {f : GL a R} (hf : f ∈ intGL a O) {x : Matrix a n R} :
    (∃ k ∈ intGL n O, f.val * x = invLastRows e k) ↔ ∃ k ∈ intGL n O, x = invLastRows e k := by
  refine ⟨fun ⟨k, hk, hx⟩ ↦ ?_, ?_⟩
  · obtain ⟨j, hj, -, hj_rows, -⟩ := exists_firstCols_eq_mul e k O 1 (one_mem _) _ (inv_mem hf) hk
    exact ⟨j, hj, by simp [hj_rows, ← hx]⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, hj, -, hj_rows, -⟩ := exists_firstCols_eq_mul e k O 1 (one_mem _) f hf hk
    exact ⟨j, hj, hj_rows.symm⟩

/-- The set of the matrices `firstCols e k` (columns `b` of `k`) with `k ∈ GL n O` is stable under
right multiplication by `GL b O`. -/
lemma exists_mul_eq_firstCols_iff {g : GL b R} (hg : g ∈ intGL b O) :
    (∃ k ∈ intGL n O, y * g.val = firstCols e k) ↔ ∃ k ∈ intGL n O, y = firstCols e k := by
  refine ⟨fun ⟨k, hk, hy⟩ ↦ ?_, ?_⟩
  · obtain ⟨j, hj, hj_cols, -⟩ := exists_firstCols_eq_mul e k O g⁻¹ (inv_mem hg) 1 (one_mem _) hk
    exact ⟨j, hj, by simp [hj_cols, ← hy]⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, hj, hj_cols, -⟩ := exists_firstCols_eq_mul e k O g hg 1 (one_mem _) hk
    exact ⟨j, hj, hj_cols.symm⟩

/-- If the subring `O` of `R` satisfies `New.IsValuationPair` (any two elements `u`, `v` of `R` are
`O`-multiples of `(1 - ε) u + ε v` for an idempotent `ε` of `O`), then an `n × b` matrix `y` is the
block of the columns `b` of an element of `GL n O` exactly when `y` has entries in `O` and a left
inverse over `O`. -/
lemma _root_.GRHReadable.New.IsValuationPair.exists_firstCols_iff (hO : IsValuationPair O) :
    (∃ k ∈ intGL n O, y = firstCols e k) ↔ IsPrimitiveMatrix O y := by
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact isPrimitiveMatrix_firstCols e hk
  -- Hermite form: `y = firstCols e k * D` with `k` integral and `D` square.
  obtain ⟨k, hk, D, -, rfl : y = firstCols e k * D, -⟩ :=
    hO.hermite (Embedding.inl.trans e.toEmbedding) y
  -- The square factor `D` is primitive, so it is an element `g` of `GL b O`.
  obtain ⟨g, hg, rfl⟩ := isPrimitiveMatrix_iff.1 ((isPrimitiveMatrix_firstCols e hk).mul_iff.1 hy)
  -- The factor `g` is absorbed into the basis.
  exact (exists_mul_eq_firstCols_iff e (inv_mem hg)).1 ⟨k, hk, by simp [Matrix.mul_assoc]⟩

end Blocks

/-! ### Lifting along a local homomorphism -/

section Lift

variable {R a b n : Type} [CommRing R] [Fintype n] [DecidableEq n] {F : Type} [CommRing F]
  {O : Subring F} {l m : Type} [Fintype l] [Fintype m]

/-- Let `π : O → R` be a surjective local homomorphism from a subring `O` of `F`. If the image under
`π` of a matrix `y` over `O` is the block `firstCols e k` of columns of some `k ∈ GL n R`, then `y`
is the block `firstCols e j` of columns of some `j ∈ GL n O`. -/
lemma exists_map_coe_eq_firstCols {π : O →+* R} [IsLocalHom π] (hπ : Surjective π)
    {e : b ⊕ a ≃ n} {y : Matrix n b O} {k : GL n R} (hy_map : y.map π = firstCols e k) :
    ∃ j ∈ intGL n O, y.map (↑) = firstCols e j := by
  -- Lift the other columns of `k`; the resulting matrix is invertible as `π` is local.
  let M : Matrix n n O := of fun i ↦ extend (e ∘ Sum.inl) (y i) (surjInv hπ ∘ k i)
  have hM_cols (i : n) (j : b) : M i (e (Sum.inl j)) = y i j :=
    (e.injective.comp Sum.inl_injective).extend_apply (y i) (surjInv hπ ∘ k i) j
  have h_map : π.mapMatrix M = k := by
    refine Matrix.ext fun i c ↦ show π (M i c) = k.val i c from ?_
    by_cases hc : ∃ j : b, (e ∘ Sum.inl) j = c
    · obtain ⟨j, rfl⟩ := hc
      simpa [hM_cols] using congr_fun₂ hy_map i j
    · simp [M, extend_apply' (y i) (surjInv hπ ∘ k i) c hc, surjInv_eq hπ]
  obtain ⟨j, hj⟩ : IsUnit M := isUnit_of_mapMatrix π (by simp [h_map])
  refine ⟨GeneralLinearGroup.map O.subtype j, MonoidHom.mem_range.2 ⟨j, rfl⟩, ?_⟩
  simp [hj, hM_cols, ← ext_iff]

end Lift

/-! ### The laws of partners -/

namespace AreMatched

variable {R a b n : Type} [CommRing R] [Fintype a] [Fintype b] [Fintype n] [DecidableEq n]

/-- Let `π : O → R` be a surjective local homomorphism from a subring `O` of `F`, and let `χ'` agree
with `χ ∘ π` on the units of `O`. If `Φ`, `Ψ` are partners for `χ` over all of `R` (supported on the
rows `a` of `k⁻¹` and the columns `b` of `k` for `k ∈ GL n R`, with values differing by the
factor `χ (det k)`), then their lifts `New.liftIntegralFn` (read through `π` on matrices over `O`,
zero on other matrices) are partners for `χ'` over `O`. -/
lemma lift_of_reduction {e : b ⊕ a ≃ n} {χ : MulChar R ℂ} {Φ : Matrix a n R → ℂ}
    {Ψ : Matrix n b R → ℂ} {F : Type} [CommRing F] {O : Subring F} (π : O →+* R)
    (hπ_local : IsLocalHom π) (hπ : Surjective π) {χ' : MulChar F ℂ}
    (hχ : ∀ u : O, IsUnit u → χ' u = χ (π u)) (h : AreMatched ⊤ e χ Φ Ψ) :
    AreMatched O e χ' (liftIntegralFn π Φ) (liftIntegralFn π Ψ) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · -- The rows of an inverse are treated as the columns of a matrix, by transposition.
    obtain ⟨X, rfl, hΦ⟩ := exists_map_coe_eq_of_liftIntegralFn_ne_zero hx
    obtain ⟨k, -, hk⟩ := (exists_invLastRows_iff_transpose e).1 (h.supp_left (X.map π) hΦ)
    rw [exists_invLastRows_iff_transpose, ← transpose_map]
    exact exists_map_coe_eq_firstCols hπ (by rwa [transpose_map])
  · obtain ⟨Y, rfl, hΨ⟩ := exists_map_coe_eq_of_liftIntegralFn_ne_zero hy
    obtain ⟨k, -, hk⟩ := h.supp_right (Y.map π) hΨ
    exact exists_map_coe_eq_firstCols hπ hk
  · -- For `k ∈ GL n O`, the identity at its image `j` over `F` is the identity of `h` at its
    -- image `m` over `R`.
    rintro _ ⟨k, rfl⟩
    let j : GL n F := GeneralLinearGroup.map O.subtype k
    let m : GL n R := GeneralLinearGroup.map π k
    have h_det : χ' j.val.det = χ m.val.det := by
      simpa [j, m, RingHom.map_det, ← O.subtype_apply] using hχ k.val.det (isUnits_det_units k)
    calc liftIntegralFn π Φ (invLastRows e j)
        = Φ (invLastRows e m) := liftIntegralFn_map_coe π Φ (invLastRows e k)
      _ = χ m.val.det * Ψ (firstCols e m) := h.apply_eq m (by simp [mem_intGL])
      _ = χ' j.val.det * liftIntegralFn π Ψ (firstCols e j) :=
        congrArg₂ (· * ·) h_det.symm (liftIntegralFn_map_coe π Ψ (firstCols e k)).symm

variable [DecidableEq a] [DecidableEq b]

variable {O : Subring R} {e : b ⊕ a ≃ n} {χ : MulChar R ℂ} {Φ : Matrix a n R → ℂ}
  {Ψ : Matrix n b R → ℂ}
/-- If `Φ`, `Ψ` are partners for `χ` over `O` (supported on the rows `a` of `k⁻¹` and the columns
`b` of `k` for `k ∈ GL n O`, with values differing by the factor `χ (det k)`), then
`χ (det g) * Φ (g * x) = Φ x` for all `g ∈ GL a O` and all `a × n` matrices `x`. -/
lemma left_mul (h : AreMatched O e χ Φ Ψ) {g : GL a R} {x : Matrix a n R} (hg : g ∈ intGL a O) :
    χ g.val.det * Φ (g.val * x) = Φ x := by
  by_cases hx : ∃ k ∈ intGL n O, x = invLastRows e k
  · -- `g * invLastRows e k = invLastRows e j`, where `j` has the same columns `firstCols` as `k`
    -- and `det j * det g = det k`
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨j, hj, hj_cols, hj_rows, hj_det⟩ := exists_firstCols_eq_mul e k O 1 (one_mem _) g hg hk
    simp only [Units.val_one, Matrix.mul_one, det_one, mul_one] at hj_cols hj_det
    calc χ g.val.det * Φ (g.val * invLastRows e k)
        = χ g.val.det * (χ j.val.det * Ψ (firstCols e j)) := by rw [← hj_rows, h.apply_eq j hj]
      _ = χ k.val.det * Ψ (firstCols e k) := by rw [← hj_det, hj_cols, map_mul]; ring
      _ = Φ (invLastRows e k) := (h.apply_eq k hk).symm
  · -- `g * x` is not of the form `invLastRows e k` either, so both sides vanish
    have h_left : Φ (g.val * x) = 0 := by_contra fun h_ne ↦
      hx ((exists_mul_eq_invLastRows_iff e hg).1 (h.supp_left (g.val * x) h_ne))
    rw [h_left, by_contra fun h_ne ↦ hx (h.supp_left x h_ne), mul_zero]

/-- If `Φ`, `Ψ` are partners for `χ` over `O` (supported on the rows `a` of `k⁻¹` and the columns
`b` of `k` for `k ∈ GL n O`, with values differing by the factor `χ (det k)`), then
`Ψ (y * g) * χ (det g) = Ψ y` for all `g ∈ GL b O` and all `n × b` matrices `y`. -/
lemma right_mul (h : AreMatched O e χ Φ Ψ) (g : GL b R) (hg : g ∈ intGL b O) (y : Matrix n b R) :
    Ψ (y * g.val) * χ g.val.det = Ψ y := by
  by_cases hy : ∃ k ∈ intGL n O, y = firstCols e k
  · -- `y * g = firstCols e j` for some `j` with the rows `invLastRows e k` and determinant
    -- `det k * det g`; compare `h.apply_eq` at `j` and at `k`, and cancel `χ (det k) ≠ 0`
    obtain ⟨k, hk, rfl⟩ := hy
    obtain ⟨j, hj, hj_cols, hj_rows, hj_det⟩ := exists_firstCols_eq_mul e k O g hg 1 (one_mem _) hk
    simp only [Units.val_one, Matrix.one_mul, det_one, mul_one] at hj_rows hj_det
    refine mul_left_cancel₀ (χ.apply_ne_zero_iff.2 (isUnits_det_units k)) ?_
    calc χ k.val.det * (Ψ (firstCols e k * g.val) * χ g.val.det)
        = χ j.val.det * Ψ (firstCols e j) := by rw [hj_det, hj_cols, map_mul]; ring
      _ = Φ (invLastRows e k) := by rw [← h.apply_eq j hj, hj_rows]
      _ = χ k.val.det * Ψ (firstCols e k) := h.apply_eq k hk
  · -- Otherwise `y * g` is not of the form `firstCols e j` either, and both sides vanish.
    have h_left : Ψ (y * g.val) = 0 := by_contra fun h_ne ↦
      hy ((exists_mul_eq_firstCols_iff e hg).1 (h.supp_right (y * g.val) h_ne))
    rw [h_left, by_contra fun h_ne ↦ hy (h.supp_right y h_ne), zero_mul]

end AreMatched

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FirstMinimumShortBases
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHermitianInvolutionSignMatrix _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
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

variable (V) in
/-- The hermitian form `V.J` takes algebraic integer values on pairs of vectors of the lattice
`V.baseLattice`. -/
lemma isIntegral_form {a b : n → E} (ha : a ∈ V.baseLattice) (hb : b ∈ V.baseLattice) :
    IsIntegral ℤ (star a ⬝ᵥ V.J *ᵥ b) := by
  -- The finite adelic image of the value is a sum of products of integral coordinates.
  have h_fin : (toAdele (star a ⬝ᵥ V.J *ᵥ b)).2 =
      ∑ i : n, star (V.vecAtPoint a i).2 * (V.vecAtPoint b i).2 := by
    rw [← stdForm_vecAtPoint]
    simp [dotProduct, stdForm, mulVec_diagonal, snd_sum]
  rw [← algebraMap_mem_Ô, ← toAdele_apply_snd, h_fin]
  exact sum_mem fun i _ ↦ mul_mem (star_mem_Ô (ha i)) (hb i)

variable (V) in
/-- The coordinates of the rational vector `a` in the basis `V.x` at the infinite place `w`, as a
vector in the Euclidean space `ℂ^n`. -/
def coordsAt (w : NumberField.InfinitePlace E) (a : n → E) : EuclideanSpace ℂ n :=
  .toLp 2 fun i : n ↦ (V.vecAtPoint a i).1 w

variable (V) in
/-- The length of `a` at one infinite place, in the coordinates of `V`, is at most its length
`‖V.archCoords a‖` over all infinite places. -/
lemma norm_coordsAt_le (w : NumberField.InfinitePlace E) (a : n → E) :
    ‖V.coordsAt w a‖ ≤ ‖V.archCoords a‖ := by
  rw [norm_eq, norm_eq, Fintype.sum_prod_type]
  -- The summand at `w` is at most the sum over all infinite places.
  exact Real.sqrt_le_sqrt <| single_le_sum (f := fun v ↦ ∑ i : n, ‖V.archCoords a (v, i)‖ ^ 2)
    (fun v _ ↦ by positivity) (mem_univ w)

variable (V) in
/-- The Cauchy–Schwarz inequality for the form at one infinite place `w`: in the embedding `Φ w`,
the value of the hermitian form `V.J` on `a` and `b` has absolute value at most the product of the
lengths of `a` and `b` at `w`. -/
lemma norm_form_le (w : NumberField.InfinitePlace E) (a b : n → E) :
    ‖Φ w (star a ⬝ᵥ V.J *ᵥ b)‖ ≤ ‖V.coordsAt w a‖ * ‖V.coordsAt w b‖ := by
  -- At `w` the value is `∑ ± star (a i) * b i` in coordinates.
  have h_place : Φ w (star a ⬝ᵥ V.J *ᵥ b) =
      ∑ i : n, star (V.coordsAt w a i) * (((s i : ℤ) : ℂ) * V.coordsAt w b i) := by
    rw [← toAdele_apply_fst, ← stdForm_vecAtPoint]
    simp [dotProduct, stdForm, mulVec_diagonal, fst_sum, coordsAt]
  calc ‖Φ w (star a ⬝ᵥ V.J *ᵥ b)‖
    _ ≤ ∑ i : n, ‖V.coordsAt w a i‖ * ‖V.coordsAt w b i‖ := by
      rw [h_place]
      exact norm_sum_le_of_le _ fun i _ ↦ by simp [abs_unit_intCast]
    _ ≤ ‖V.coordsAt w a‖ * ‖V.coordsAt w b‖ := by
      rw [norm_eq, norm_eq]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

variable (V) in
/-- At each infinite place `w`, the value of the hermitian form `V.J` on `a` and `b`, embedded by
`Φ w`, has absolute value at most the product of the lengths of `a` and `b` over all infinite
places. -/
lemma norm_form_le_norm_archCoords_mul (w : NumberField.InfinitePlace E) (a b : n → E) :
    ‖Φ w (star a ⬝ᵥ V.J *ᵥ b)‖ ≤ ‖V.archCoords a‖ * ‖V.archCoords b‖ := by
  grw [V.norm_form_le w a b, V.norm_coordsAt_le w a, V.norm_coordsAt_le w b]

/-- Two vectors of the lattice of `V` whose lengths have product less than `1` are orthogonal for
the hermitian form `V.J`. -/
lemma form_eq_zero_of_norm_mul_lt_one {a b : n → E} (ha : a ∈ V.baseLattice)
    (hb : b ∈ V.baseLattice) (h_short : ‖V.archCoords a‖ * ‖V.archCoords b‖ < 1) :
    star a ⬝ᵥ V.J *ᵥ b = 0 := by
  -- The value of the form is an algebraic integer whose conjugates have norm less than `1`.
  exact eq_zero_of_forall_norm_lt_one (V.isIntegral_form ha hb) fun w ↦
    (V.norm_form_le_norm_archCoords_mul w a b).trans_lt h_short

/-- A definite space has no nonzero isotropic vector. Let `V` be a hermitian space with a point over
the CM field `E`: a matrix `J = V.J` over `E` and an invertible adelic matrix `x` with `xᴴJx` equal
to `diag(s)` at the infinite places and `1` at the finite places, for signs `s i = ±1` indexed by
the finite type `n`. If all signs are equal and `ξ ∈ E^n` has `ξᴴJξ = 0`, then `ξ = 0`. -/
lemma eq_zero_of_isotropic_of_definite {s : n → ℤˣ} {V : Space E n s}
    (h_definite : ∀ i j : n, s i = s j) (ξ : n → E) (h_iso : star ξ ⬝ᵥ V.J *ᵥ ξ = 0) :
    ξ = 0 := by
  -- Let `v` be the coordinates `x⁻¹ξ` at an infinite place `w`. There the value of the form is
  -- `vᴴ diag(s) v`, which is `± vᴴ v` as all signs are equal.
  ext i
  let w : NumberField.InfinitePlace E := Classical.ofNonempty
  let v : n → ℂ := fun j : n ↦ (V.vecAtPoint ξ j).1 w
  have h_form : star v ⬝ᵥ signMatrix s *ᵥ v = 0 := by
    rw [← stdForm_dotProduct_fst, V.stdForm_vecAtPoint, h_iso]
    simp
  have h_sign : signMatrix s *ᵥ v = ((s i : ℤ) : ℂ) • v := by
    ext j
    simp [signMatrix, mulVec_diagonal, h_definite j i]
  have h_norm : star v ⬝ᵥ v = 0 := by
    rw [h_sign, dotProduct_smul] at h_form
    simpa using h_form
  have h_vec : v = 0 := dotProduct_star_self_eq_zero.1 h_norm
  exact congrFun (eq_zero_of_vecAtPoint_fst_eq_zero h_vec) i

/-! ### Lower bounds for the first minimum -/

/-- If all signs are equal, so that `V` is definite, then its first minimum is at least `1`: every
nonzero lattice vector has length at least `1`. -/
lemma one_le_firstMinimum (h_definite : ∀ i j : n, s i = s j) : 1 ≤ V.firstMinimum := by
  -- A lattice vector of length less than `1` is isotropic, hence zero.
  refine le_firstMinimum_iff.2 ⟨le_rfl, fun y hy hy_ne ↦ le_of_not_gt fun h_short ↦ ?_⟩
  have h_iso : star y ⬝ᵥ V.J *ᵥ y = 0 := form_eq_zero_of_norm_mul_lt_one hy hy
    ((mul_le_of_le_one_right (norm_nonneg _) h_short.le).trans_lt h_short)
  exact hy_ne (eq_zero_of_isotropic_of_definite h_definite y h_iso)

/-- Let `V` be a hermitian space with a point over the CM field `E`: a matrix `J` and an adelic `x`
with `xᴴJx = diag(s)` at the infinite places and `1` at the finite places. If all signs `s i` are
equal, so that `V` is definite, then for every `g` in the adelic unitary group `G E s` the moved
space `V.move g`, with point `xg`, has `firstMinimum` equal to `1`. Here `firstMinimum` is
`min(1, inf ‖y‖)`, with `y` running over the nonzero vectors of `baseLattice` and `‖y‖` the norm of
`archCoords y`. -/
lemma firstMinimum_move_eq_one (h_definite : ∀ i j : n, s i = s j) (g : G E s) :
    (V.move g).firstMinimum = 1 :=
  le_antisymm firstMinimum_le_one (one_le_firstMinimum h_definite)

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

/-- Let `V` be a hermitian space over the CM field `E`, given by a matrix `V.J` over `E` and a point
`x`, and let `V.baseLattice = E^n ∩ x_f Ô^n` be the `y` with `x⁻¹ y` integral at the finite places.
Let `d` be in the different of `E` and `a ∈ E ^ n`. If the trace from `E` to `ℚ` of `ξᴴ V.J a` is an
integer for every `ξ` in `V.baseLattice`, then `d • a` lies in `V.baseLattice`. -/
lemma smul_mem_baseLattice_of_trace_int {d : 𝓞 E} (h_diff : d ∈ differentIdeal ℤ (𝓞 E))
    {a : n → E} (h_trace : ∀ ξ : n → E, ξ ∈ V.baseLattice →
      ∃ k : ℤ, (Algebra.trace ℚ E (star ξ ⬝ᵥ V.J *ᵥ a) : ℝ) = k) :
    d.val • a ∈ V.baseLattice := by
  intro i
  change (V.vecAtPoint (d.val • a) i).2 ∈ Ô E
  -- The character `ψf` kills the pairing of `a` with every integral finite adelic vector `y`: the
  -- condition is closed, so the dense rational vectors suffice.
  have h_dense : DenseRange fun (ξ : n → E) (i : n) ↦ (V.vecAtPoint ξ i).2 := by
    have h_factor : (fun (ξ : n → E) (i : n) ↦ (V.vecAtPoint ξ i).2) =
        (fun y : n → 𝔸f E ↦ V.xFin⁻¹ • y) ∘ Pi.map fun _ : n ↦ algebraMap E (𝔸f E) := by
      funext ξ i
      -- `-coe_units_inv` keeps the inverse of the point in the form that `map_inv` produces.
      simp [-coe_units_inv, xFin, ← map_inv, mulVec, vecAtPoint, dotProduct, snd_sum,
        Units.smul_def]
    rw [h_factor]
    exact (MulAction.surjective V.xFin⁻¹).denseRange.comp
      (.piMap fun _ ↦ denseRange_algebraMap_finAdele) (by fun_prop)
  have h_char : ∀ y : n → 𝔸f E, (∀ i ∈ Set.univ, y i ∈ (Ô E : Set (𝔸f E))) →
      ψf E (star y ⬝ᵥ snd ∘ V.vecAtPoint a) = 1 := by
    refine isClosed_property h_dense
      (isClosed_imp (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ô)
        (isClosed_eq (by fun_prop) continuous_one)) fun ξ hξ ↦ ?_
    obtain ⟨k, hk⟩ := h_trace ξ fun j ↦ hξ j trivial
    have h_pair : (star fun j : n ↦ (V.vecAtPoint ξ j).2) ⬝ᵥ snd ∘ V.vecAtPoint a =
        algebraMap E (𝔸f E) (star ξ ⬝ᵥ V.J *ᵥ a) := by
      rw [← toAdele_apply_snd, ← stdForm_vecAtPoint]
      simp [dotProduct, stdForm, mulVec_diagonal, snd_sum]
    rw [h_pair, ψf_coe]
    exact fourierChar_eq_one_iff.2 ⟨k, hk⟩
  -- So the finite part of each coordinate of `V.vecAtPoint a` lies in the inverse different.
  have h_inv_diff (u : 𝔸f E) (hu : u ∈ Ô E) : ψf E (u * (V.vecAtPoint a i).2) = 1 := by
    simpa using h_char (Pi.single i (star u)) (by simp [star_mem_Ô, hu, Pi.single_apply, apply_ite])
  simpa [↓map_smulₛₗ] using forall_ψf_mul_eq_one_iff.1 h_inv_diff d h_diff

/-- For `d` in `E` and a vector `x` of the archimedean coordinate space, the real inner product of
`x` with the coordinates of `(2 / d) ξ`, written with the components `(V.vecAtPoint ξ i).1 w` at the
infinite places `w` and the embeddings `Φ w` of `E`: the factor `1 / d` moves onto `x` as division
by the conjugate of `Φ w d`. -/
lemma inner_archCoords_two_div_smul (d : E) (x : EuclideanSpace ℂ (InfinitePlace E × n))
    (ξ : n → E) : ⟪x, V.archCoords ((2 / d) • ξ)⟫ = ∑ w : InfinitePlace E,
      2 * (∑ i : n, star ((V.vecAtPoint ξ i).1 w) * (x ⟨w, i⟩ / star (Φ w d))).re := by
  have h_term (z v e : ℂ) : ⟪z, 2 / e * v⟫ = 2 * (star v * (z / star e)).re := by
    simp [inner, div_eq_mul_inv]
    ring
  have h_smul : V.archCoords ((2 / d) • ξ) =
      WithLp.toLp 2 fun p : InfinitePlace E × n ↦ 2 / Φ p.1 d * (V.vecAtPoint ξ p.2).1 p.1 := by
    simp [archCoords, map_ofNat]
  simp only [h_smul, PiLp.inner_apply, sum_prod_type, h_term, mul_sum, Complex.re_sum]

/-- A set `S` of rational vectors spans `E ^ n` over `E` if the archimedean coordinates
`V.archCoords ξ` (the components of `x⁻¹ ξ` at the infinite places, `x` the point of `V`) of its
members span their space over `ℝ`. -/
lemma span_eq_top_of_span_archCoords {S : Set (n → E)}
    (h_span : span ℝ (V.archCoords '' S) = ⊤) : span E S = ⊤ := by
  -- A linear form `φ` on `E ^ n` extends at a place `w` to a real linear map `ψ` on the
  -- coordinate space. If `φ` vanishes on `S`, then `ψ = 0`, so `φ = 0`.
  by_contra h_ne
  obtain ⟨φ, hφ_ne, hφ⟩ := (span E S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 h_ne)
  let w : InfinitePlace E := Classical.arbitrary _
  let ψ : EuclideanSpace ℂ (InfinitePlace E × n) →ₗ[ℝ] ℂ :=
    { toFun u := ∑ i : n, (∑ j : n, (V.x.val i j).1 w * u (w, j)) * Φ w (φ (Pi.single i 1))
      map_add' u v := by simp [mul_add, add_mul, sum_add_distrib]
      map_smul' t u := by simp [mul_sum, sum_mul, mul_assoc, mul_left_comm] }
  have h_extend (ξ : n → E) : ψ (V.archCoords ξ) = Φ w (φ ξ) := by
    have h_frame (i : n) : ∑ j : n, (V.x.val i j).1 w * V.archCoords ξ (w, j) = Φ w (ξ i) := by
      simpa [mulVec, dotProduct, fst_sum, archCoords] using congrArg (fun v : n → 𝔸 E ↦ (v i).1 w)
        (show V.x.val *ᵥ V.vecAtPoint ξ = toAdele ∘ ξ by simp [vecAtPoint])
    have h_sum : φ ξ = ∑ i : n, ξ i * φ (Pi.single i 1) := by
      simpa using congrArg φ (pi_eq_sum_univ' ξ)
    simp [ψ, h_frame, h_sum]
  have hψ : ψ = 0 := LinearMap.ext_on h_span <| Set.forall_mem_image.2 fun ξ hξ ↦ by
    simp [h_extend, LinearMap.mem_ker.1 (hφ (subset_span hξ))]
  exact hφ_ne (LinearMap.ext fun ξ ↦ by simpa [hψ] using (h_extend ξ).symm)

section

variable {E n : Type*} [Field E] [NumberField E] [Fintype n]

variable (E n) in
/-- The constant `6 N (f n)²` in the bound for short bases, where `f` is the number of infinite
places of `E` and `n` is the rank. -/
noncomputable abbrev shortBasisConst (N : ℕ) : ℕ :=
  6 * N * (Core.numInfPlaces E * Fintype.card n) ^ 2

end

end New.Space

end ShortBasis

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.DefiniteClassSums
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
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

/-- Points with a bounded rational frame from `H` are compact modulo the rational isometries in `H`:
for a compact set `C` of adelic matrices and a subgroup `H` of `GL n E` there is a compact
`K ⊆ G E s` such that, whenever `x g⁻¹ x⁻¹ r ∈ C` for some `r ∈ H` (`x` the point of `V`,
`V.toRatCoords g = x g x⁻¹`, `toAdele` embeds `E` in its adeles), some element `γ` of the group
`U V.J` of rational isometries lies in `H` and has `V.ratEmbed γ * g ∈ K`. -/
lemma exists_isCompact_of_bounded_frame {C : Set (Matrix n n (𝔸 E))} (hC : IsCompact C)
    (H : Subgroup (GL n E)) :
    ∃ K : Set (G E s), IsCompact K ∧
      ∀ (g : G E s) (r : H),
        (V.toRatCoords g⁻¹ : GL n (𝔸 E)).val * (r : GL n E).val.map toAdele ∈ C →
        ∃ γ : U V.J, V.ratEmbed γ * g ∈ K ∧ γ.val ∈ H := by
  -- The Gram matrix `gram r` takes finitely many values on the `r` with `x g⁻¹ x⁻¹ r ∈ C`. For
  -- each value `T` fix one `rep T ∈ H`; then `γ = rep (gram r) r⁻¹` is a rational isometry and
  -- `(γ g)⁻¹` lies in `x⁻¹ C (rep T)⁻¹ x`.
  let gram (r : H) : Matrix n n E := r.val.valᴴ * V.J * r.val
  let rep : Matrix n n E → H := gram.invFun
  let gramValues : Set (Matrix n n E) :=
    {T | T.map toAdele ∈ (fun c ↦ cᴴ * V.J.map toAdele * c) '' C}
  -- a compact set of adelic matrices contains finitely many rational ones
  have h_finite : gramValues.Finite :=
    finite_setOf_map_toAdele_mem (hC.image_of_continuous fun c ↦ cᴴ * V.J.map toAdele * c)
  let rightFactor (T : Matrix n n E) : Matrix n n (𝔸 E) :=
    ((rep T : GL n E).val.map toAdele)⁻¹ * V.x.val
  refine ⟨(G.adeleMatrix ⁻¹' ((V.x⁻¹.val • C) * rightFactor '' gramValues))⁻¹,
    (G.isClosedEmbedding_adeleMatrix.isCompact_preimage
      ((hC.smul V.x⁻¹.val).mul (h_finite.image rightFactor).isCompact)).inv, fun g r hr ↦ ?_⟩
  let c : Matrix n n (𝔸 E) := (V.toRatCoords g⁻¹ : GL n (𝔸 E)).val * r.val.val.map toAdele
  -- `x g⁻¹ x⁻¹` is an isometry of the adelic form, so `c` and `r` have one Gram matrix
  have h_gram_map : cᴴ * V.J.map toAdele * c = (gram r).map toAdele := by
    unfold c
    rw [U.gram_invariant]
    simp [gram]
  let γ : U V.J := ⟨(rep (gram r)).val * r.val⁻¹,
    gram_mul_of_gram_eq (gram.invFun_eq ⟨r, rfl⟩) (gram_inv_of_gram_eq rfl)⟩
  refine ⟨γ, ?_, (rep (gram r) * r⁻¹).prop⟩
  have h_mat : (V.x⁻¹.val • c) * rightFactor (gram r) = (V.ratEmbed γ * g)⁻¹.adeleMatrix := by
    simp [c, γ, rep, rightFactor, ratEmbed, toRatCoords, G.adeleMatrix, mul_assoc, U.map]
  show (V.ratEmbed γ * g)⁻¹.adeleMatrix ∈ (V.x⁻¹.val • C) * rightFactor '' gramValues
  rw [← h_mat]
  exact Set.mul_mem_mul (Set.smul_mem_smul_set hr) (Set.mem_image_of_mem _ ⟨c, hr, h_gram_map⟩)

end New.Space

end MahlerSpace

/-!
## Unimodularity and the integral over [G] as a class sum

The Haar measures of `New.Gf` (finite points) and `New.G` (all adelic points) are right invariant.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.Basic
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The function e_λ(x) = ∏_w e_{λ_w}(x_w) on G_∞, for a family of doubled parameters l_w = 2λ_w. It
is the product over the infinite places of the functions `dsKernel` on U(diag s), each the formal
degree times the conjugate of the discrete series coefficient. -/
abbrev typeKernel (l : NumberField.InfinitePlace E → n → ℤ) (s : n → ℤˣ) (x : GInf E s) : ℂ :=
  ∏ w : NumberField.InfinitePlace E, dsKernel (l w) (x w)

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
-- module Solutions.GRHReadable.Lib.CM.Sigma.ThetaSections
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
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

/-- The zeros of θ, the twisted translate of the sigma function by t normalised to θ(0) = 1, are
simple: where z + t lies in the lattice Λ, that is, where θ vanishes, the derivative of θ is not
zero. -/
lemma deriv_θ_ne_zero (hz : z + C.t ∈ C.Λ) : deriv C.θ z ≠ 0 := by
  -- θ is an exponential times w ↦ σ(w + t), divided by a constant, and σ has a simple zero at the
  -- lattice point z + t.
  let c : ℂ := C.twistedTranslate 1 C.t C.σ 0
  let e : ℂ → ℂ := fun w : ℂ ↦ cexp (-(C.hermitianForm C.t w + C.hermitianForm C.t C.t / 2))
  have h_θ : C.θ = fun w : ℂ ↦ e w * C.σ (w + C.t) / c :=
    funext fun w ↦ by simp [θ, c, e, thetaShift_apply]
  have h_deriv : deriv C.θ z = e z * deriv C.σ (z + C.t) / c := by
    rw [h_θ, deriv_div_const, deriv_fun_mul (by fun_prop) (by fun_prop), deriv_comp_add_const,
      sigma_eq_zero_iff.mpr hz, mul_zero, zero_add]
  have hc_ne : c ≠ 0 := by simp [c, thetaShift_apply, t_notMem]
  rw [h_deriv]
  exact div_ne_zero (mul_ne_zero (exp_ne_zero _) (deriv_sigma_ne_zero hz)) hc_ne

/-! ### The curve in the coordinates x, y, and the addition formula for θ -/

/-- Let `C` be a CM lattice: a lattice `Λ` with a point `t` of order two modulo `Λ`, scaled so that
`℘''(t) = 2`, together with a square root `a₁` of `12 ℘(t)`. Then the discriminant g₂³ − 27g₃² of
`Λ` equals a₁⁴ − 64. -/
lemma disc_eq : C.g₂ ^ 3 - 27 * C.g₃ ^ 2 = C.a₁ ^ 4 - 64 := by grind [g₃_eq, a₁_sq, g₂_eq]

/-- Let ℘ be the Weierstrass function of the lattice `Λ` of `C`, let `t` be its point of order two
(normalised so that ℘''(t) = 2), and let `a₁` be the chosen square root of 12℘(t). Then the function
`x(z) = ℘(z + t) - ℘(t)` satisfies the differential equation `x'² = x (4 x² + a₁² x + 4)` away from
its poles `t + Λ`. -/
lemma deriv_translatedX_sq (hz : z + C.t ∉ C.Λ) :
    deriv C.translatedX z ^ 2 =
      C.translatedX z * (4 * C.translatedX z ^ 2 + C.a₁ ^ 2 * C.translatedX z + 4) := by
  -- Expand ℘′² = 4℘³ − g₂℘ − g₃ at the root ℘(t), where 12℘(t) = a₁² and 12℘(t)² − g₂ = 4.
  rw [show deriv C.translatedX z = ℘'[C.periodPair] (z + C.t) by simp [translatedY, fieldEq],
    derivWeierstrassP_sq _ _ hz, g₃_eq, g₂_eq, a₁_sq, translatedX]
  ring

/-- For the lattice `Λ` of `C`, with Weierstrass function ℘ of `Λ`, let `t` be the point of order
two of `C` (normalised so that ℘''(t) = 2) and let `a₁` be the chosen square root of 12℘(t). If
z + t ∉ Λ, then x(z) = ℘(z + t) − ℘(t) (`translatedX`) and y(z) = ½(℘′(z + t) − a₁x(z))
(`translatedY`) satisfy the Weierstrass equation y(z)² + a₁x(z)y(z) = x(z)³ + x(z). -/
lemma weierstrass_equation (hz : z + C.t ∉ C.Λ) :
    C.translatedY z ^ 2 + C.a₁ * C.translatedX z * C.translatedY z =
      C.translatedX z ^ 3 + C.translatedX z := by
  -- Substitute x′ = 2y + a₁x into the differential equation for x.
  have h_sq : (2 * C.translatedY z + C.a₁ * C.translatedX z) ^ 2 =
      C.translatedX z * (4 * C.translatedX z ^ 2 + C.a₁ ^ 2 * C.translatedX z + 4) := by
    rw [← deriv_translatedX, C.deriv_translatedX_sq hz]
  linear_combination h_sq / 4

/-- Let `C` be a lattice `Λ` with a point `t` of order two modulo `Λ` (with the normalisations of
`CMLattice d`). Let `σ` be the sigma function of `Λ`, and let `θ` (`C.θ`) be the translate of `σ` by
`t` multiplied by an exponential factor, normalised so that `θ(0) = 1`. Then there is a constant `K`
with `K σ(z)² = x(z) θ(z)²` for all `z ∉ Λ − t`, where `x(z) = ℘(z + t) − ℘(t)`. -/
lemma exists_mul_sigma_sq_eq_translatedX_mul_theta_sq :
    ∃ K : ℂ, ∀ z : ℂ, z + C.t ∉ C.Λ → K * C.σ z ^ 2 = C.translatedX z * C.θ z ^ 2 := by
  -- The elliptic function xθ²/σ² has at most double poles on Λ, so it is a℘ + K; as x(0) = 0 it has
  -- no pole at 0, so a = 0. Without denominators: up to the constant c², xθ² is the translate by t
  -- of P = (℘ − ℘(t))σ², and the theta functions of this type are spanned by ℘σ² and σ².
  let P : ℂ → ℂ := C.weierstrassPMulSq C.σ - ℘[C.periodPair] C.t • C.σ ^ 2
  let c : ℂ := C.twistedTranslate 1 C.t C.σ 0
  have hc_ne : c ≠ 0 := by simp [c, thetaShift_apply, t_notMem]
  have hP : P ∈ (2 • C.hermitianForm).thetaSpace (sigmaSign C.periodPair ^ 2) :=
    thetaSpace_two_eq_span_sigma.ge
      (Submodule.mem_span_pair.2 ⟨1, -℘[C.periodPair] C.t, by module⟩)
  have h_dual : C.t ∈ (2 • C.hermitianForm).dualLattice := ThetaTori.mem_dualLattice_nsmul.2
    (isAppellHumbert_hermitianForm.le_dualLattice (by simpa only [two_smul] using C.two_t_mem))
  have h_translate {z : ℂ} (hz : z + C.t ∉ C.Λ) :
      C.twistedTranslate 2 C.t P z = c ^ 2 * (C.translatedX z * C.θ z ^ 2) := by
    have h_sq : C.twistedTranslate 2 C.t (C.σ ^ 2) z = (c * C.θ z) ^ 2 := by
      rw [θ, mul_div_cancel₀ _ hc_ne, twistedTranslate, twistedTranslate, one_smul, thetaShift_pow,
        Pi.pow_apply]
    have h_value : P (z + C.t) = C.translatedX z * (C.σ ^ 2) (z + C.t) := by
      simp [P, weierstrassPMulSq_of_notMem hz, translatedX, sub_mul]
    rw [twistedTranslate, thetaShift_apply_apply] at h_sq ⊢
    linear_combination C.translatedX z * h_sq + cexp (-((2 • C.hermitianForm) C.t z +
      (2 • C.hermitianForm) C.t C.t / 2)) * h_value
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1
    (thetaSpace_two_eq_span_sigma.le (IsAppellHumbert.thetaShift_mem_of_mem_dualLattice h_dual hP))
  have ha : a = 0 := by
    simpa [h_translate (z := 0) (by simpa using C.t_notMem),
      weierstrassPMulSq_of_mem (zero_mem C.Λ), translatedX] using congrFun hab 0
  refine ⟨b / c ^ 2, fun z hz ↦ ?_⟩
  have h_value : b * C.σ z ^ 2 = c ^ 2 * (C.translatedX z * C.θ z ^ 2) := by
    simpa [ha, h_translate hz] using congrFun hab z
  rw [div_mul_eq_mul_div, h_value, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc_ne)]

/-- Let Λ be the lattice of `C` with 2-torsion point t, σ the sigma function of Λ, θ = `C.θ`, and
x(z) = ℘(z + t) − ℘(t) the function `translatedX`. For z with z + t ∉ Λ (so that x(z) is defined),
σ(z)² = x(z)·θ(z)². -/
lemma sigma_sq_eq_translatedX_mul_theta_sq {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    C.σ z ^ 2 = C.translatedX z * C.θ z ^ 2 := by
  -- Kσ² = xθ² for a constant K. The second derivatives at 0, where σ = x = y = 0 and
  -- σ′ = θ = y′ = 1, are 2K and 2.
  obtain ⟨K, hK⟩ := C.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq
  have h_second : deriv (fun w ↦ K * (2 * C.σ w * deriv C.σ w)) 0 =
      deriv (fun w ↦ (2 * C.translatedY w + C.a₁ * C.translatedX w) * C.θ w ^ 2 +
        C.translatedX w * (2 * C.θ w * deriv C.θ w)) 0 :=
    EqOn.deriv (fun w ↦ C.mul_sigma_mul_deriv_sigma_eq_of_mul_sigma_sq_eq hK)
      C.isOpen_setOf_add_t_notMem (show (0 : ℂ) + C.t ∉ C.Λ by simpa using C.t_notMem)
  have h_two : K * 2 = 2 := by
    simpa (disch := fun_prop) [show C.translatedX 0 = 0 by simp [translatedX]] using h_second
  linear_combination hK z hz - C.σ z ^ 2 / 2 * h_two

/-- Let t be the point of order two of C, a₁ the chosen square root of 12℘(t), σ the sigma function
of Λ, and θ its normalised translate by t. For z with z + t ∉ Λ, the entire function
G = `translatedYThetaCube` = σ·(σ′θ − σ·(θ′ + ½a₁θ)) has the value y(z)θ(z)³. Here
y(z) = ½(℘′(z + t) − a₁(℘(z + t) − ℘(t))) is `translatedY`. -/
lemma translatedYThetaCube_eq_translatedY_mul_theta_cube {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    C.translatedYThetaCube z = C.translatedY z * C.θ z ^ 3 := by
  -- In G = σσ′θ − σ²(θ′ + ½a₁θ), replace σ² by xθ² and σσ′ by half the derivative of xθ².
  have h_sq (w : ℂ) (hw : w + C.t ∉ C.Λ) : 1 * C.σ w ^ 2 = C.translatedX w * C.θ w ^ 2 := by
    rw [one_mul, C.sigma_sq_eq_translatedX_mul_theta_sq hw]
  have h_def : C.translatedYThetaCube z =
      C.σ z * (deriv C.σ z * C.θ z - C.σ z * (deriv C.θ z + C.a₁ / 2 * C.θ z)) := rfl
  linear_combination h_def - (deriv C.θ z + C.a₁ / 2 * C.θ z) * h_sq z hz +
    C.θ z / 2 * C.mul_sigma_mul_deriv_sigma_eq_of_mul_sigma_sq_eq h_sq hz

/-- For z with z + t ∉ Λ, both σ(z)² = x(z)θ(z)² and G(z) = y(z)θ(z)³, with x(z) = ℘(z + t) − ℘(t),
y(z) = ½(℘′(z + t) − a₁x(z)) and G = `translatedYThetaCube`: powers of θ clear the poles of x and
y. -/
lemma sigma_sq_eq_and_translatedYThetaCube_eq (z : ℂ) (hz : z + C.t ∉ C.Λ) :
    C.σ z ^ 2 = C.translatedX z * C.θ z ^ 2 ∧
      C.translatedYThetaCube z = C.translatedY z * C.θ z ^ 3 :=
  ⟨C.sigma_sq_eq_translatedX_mul_theta_sq hz,
    C.translatedYThetaCube_eq_translatedY_mul_theta_cube hz⟩

/-- For all complex z, G² + a₁σ²θG = σ⁶ + σ²θ⁴, where G = `New.CMLattice.translatedYThetaCube`. This
is the curve equation y² + a₁xy = x³ + x multiplied by θ⁶, with G in the role of yθ³. -/
lemma translatedYThetaCube_sq_add (z : ℂ) :
    C.translatedYThetaCube z ^ 2 + C.a₁ * C.σ z ^ 2 * C.θ z * C.translatedYThetaCube z =
      C.σ z ^ 6 + C.σ z ^ 2 * C.θ z ^ 4 := by
  -- Both sides are entire. Off `t + Λ` this is `weierstrass_equation` times θ⁶, by σ² = xθ² and
  -- G = yθ³.
  revert z
  refine C.eq_of_eq_off_lattice C.t (by fun_prop [translatedYThetaCube]) (by fun_prop) fun z hz ↦ ?_
  rw [show C.σ z ^ 6 = (C.σ z ^ 2) ^ 3 by ring, C.sigma_sq_eq_translatedX_mul_theta_sq hz,
    C.translatedYThetaCube_eq_translatedY_mul_theta_cube hz]
  linear_combination C.θ z ^ 6 * C.weierstrass_equation hz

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

namespace New.CMLattice

open _root_.Submodule _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.IsAppellHumbert

variable {d : ℕ} (C : CMLattice d)

/-- At a zero z of a section F of degree n, the derivative obeys the same law as F: for l in the
lattice Λ, F′(z + l) = (χ(l)·exp(H(l, z) + H(l, l)/2))ⁿ·F′(z), with χ the multiplier and H the
hermitian form of C. -/
lemma deriv_add_of_mem_sections {n : ℕ} {F : ℂ → ℂ} (hF : F ∈ C.sections n) {l z : ℂ}
    (hl : l ∈ C.Λ) (hz : F z = 0) :
    deriv F (z + l) =
      (C.multiplier l * cexp (C.hermitianForm l z + C.hermitianForm l l / 2)) ^ n * deriv F z := by
  obtain ⟨F_diff, F_add⟩ := C.mem_sections_iff.1 hF
  let e : ℂ → ℂ := fun w : ℂ ↦
    (C.multiplier l * cexp (C.hermitianForm l w + C.hermitianForm l l / 2)) ^ n
  have h_law : (fun w : ℂ ↦ F (w + l)) = fun w : ℂ ↦ e w * F w := funext (F_add l hl)
  -- The product rule, in which the term with the derivative of the factor `e` vanishes with `F z`.
  rw [← deriv_comp_add_const, h_law, deriv_fun_mul (by fun_prop) (F_diff z), hz, mul_zero,
    zero_add]

attribute [local simp] _root_.GRHReadable.New.CMLattice.monomialSection
/-- For a CM lattice `C` with lattice `Λ`, Weierstrass function ℘, sigma function σ, point of order
two `t`, and constant `a₁`, let x(z) = ℘(z + t) − ℘(t) and y(z) = ½(℘′(z + t) − a₁x(z)). Let G be
the entire function equal to yθ³ off t + Λ, and let the monomial of e = (a, b, c) be θ^a·(σ²)^b·G^c,
a section of degree a + 2b + 3c. If z + t ∉ Λ, this monomial at z equals θ(z)^{a+2b+3c} x(z)^b
y(z)^c. -/
lemma monomialSection_eq (e : ℕ × ℕ × ℕ) (z : ℂ) (hz : z + C.t ∉ C.Λ) :
    C.monomialSection e z =
      C.θ z ^ monomialDeg e * (C.translatedX z ^ e.2.1 * C.translatedY z ^ e.2.2) := by
  simp only [monomialSection, Pi.mul_apply, Pi.pow_apply]
  rw [C.sigma_sq_eq_translatedX_mul_theta_sq hz,
    C.translatedYThetaCube_eq_translatedY_mul_theta_cube hz]
  ring

/-- For a triple e = (a, b, c), the monomial `C.monomialSection e` = θ^a(σ²)^b G^c is a section of
degree `monomialDeg e` = a + 2b + 3c. That is, it is a theta function for the lattice Λ of `C` with
hermitian form (a + 2b + 3c)H and multiplier χ^(a+2b+3c). -/
lemma monomialSection_mem (e : ℕ × ℕ × ℕ) : C.monomialSection e ∈ C.sections (monomialDeg e) := by
  -- Both sides of the functional equation for `l` are entire, so it suffices to prove it off
  -- `-t + Λ`. There `monomialSection_eq` writes the monomial as `θ ^ monomialDeg e` times a
  -- periodic function.
  refine C.mem_sections_iff.2 ⟨C.differentiable_monomialSection e, fun l hl ↦ ?_⟩
  refine C.eq_of_eq_off_lattice C.t (by fun_prop) (by fun_prop) fun z hz ↦ ?_
  have hzl : z + l + C.t ∉ C.Λ := by rwa [add_right_comm, add_mem_cancel_right hl]
  have hx_periodic : C.translatedX (z + l) = C.translatedX z := C.translatedX_add_of_mem z hl
  have hy_periodic : C.translatedY (z + l) = C.translatedY z := by
    rw [translatedY, translatedY, hx_periodic, add_right_comm z l,
      C.derivWeierstrassP_add_coe (z + C.t) ⟨l, hl⟩]
  have hθ : C.θ (z + l) =
      C.multiplier l * cexp (C.hermitianForm l z + C.hermitianForm l l / 2) * C.θ z := by
    simpa using (C.mem_sections_iff.1 C.theta_mem).2 l hl z
  rw [C.monomialSection_eq e _ hzl, C.monomialSection_eq e z hz, hx_periodic, hy_periodic, hθ,
    mul_pow, mul_assoc]

/-- Every section of degree 0, that is, every entire Λ-periodic function, is constant. The right
side 1 is the unit of the semiring of subspaces of the algebra ℂ → ℂ: the constant functions. -/
lemma sections_zero_le_const : C.sections 0 ≤ 1 := by
  -- `apply_smul_of_nonpos` gives `f (t • u) = exp (t² B u u / 2) * f 0`; take `B = 0` and `u = 1`.
  intro f hf
  exact ⟨f 0, funext fun t ↦ by simpa using (apply_smul_of_nonpos hf 1 (by simp) t).symm⟩

/-- For a ≠ 0, the zeros of z ↦ (T_uθ)(az) are simple, where T_u = `C.twistedTranslate 1 u` is the
twisted translation by u. -/
lemma deriv_twistedTranslate_theta_comp_mul_ne_zero (u : ℂ) {a z : ℂ} (ha : a ≠ 0)
    (hz : C.twistedTranslate 1 u C.θ (a * z) = 0) :
    deriv (fun w : ℂ ↦ C.twistedTranslate 1 u C.θ (a * w)) z ≠ 0 := by
  -- `T_u θ` is an exponential times `w ↦ θ (w + u)`, and the zeros of `θ` are simple.
  let e : ℂ → ℂ := fun w : ℂ ↦ cexp (-(C.hermitianForm u w + C.hermitianForm u u / 2))
  have hT : C.twistedTranslate 1 u C.θ = fun w : ℂ ↦ e w * C.θ (w + u) :=
    funext fun w ↦ by simp [e, RealComplexForm.thetaShift_apply]
  have hθ : C.θ (a * z + u) = 0 := by simpa [hT, e, -theta_eq_zero_iff] using hz
  rw [deriv_comp_mul_left, hT, deriv_fun_mul (by fun_prop) (by fun_prop), hθ, mul_zero, zero_add,
    deriv_comp_add_const]
  exact smul_ne_zero ha (mul_ne_zero (exp_ne_zero _) (C.deriv_θ_ne_zero (C.theta_eq_zero_iff.1 hθ)))

/-- Let f and g be entire functions such that the zeros of g are simple and f vanishes at each of
them. Then f/g, with the value f′(z)/g′(z) at a zero z of g, is entire. -/
lemma differentiable_ite_deriv_div_deriv {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h_simple : ∀ z : ℂ, g z = 0 → deriv g z ≠ 0)
    (h_zero : ∀ z : ℂ, g z = 0 → f z = 0) :
    Differentiable ℂ fun z : ℂ ↦ if g z = 0 then deriv f z / deriv g z else f z / g z := by
  intro z
  by_cases hz : g z = 0
  · -- Divide both functions by `· - z` before taking the quotient.
    have h_dslope {F : ℂ → ℂ} (hF : Differentiable ℂ F) : DifferentiableAt ℂ (dslope F z) z :=
      differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hF.differentiableOn) z
    have h_ne : dslope g z z ≠ 0 := by simpa using h_simple z hz
    refine ((h_dslope hf).div (h_dslope hg) h_ne).congr_of_eventuallyEq ?_
    filter_upwards [(h_dslope hg).continuousAt.eventually_ne h_ne] with w hw
    obtain rfl | hwz := eq_or_ne w z
    · simp [hz]
    · have h_slope {F : ℂ → ℂ} (hF : F z = 0) : dslope F z w = F w / (w - z) := by
        rw [dslope_of_ne _ hwz, slope_def_field, hF, sub_zero]
      have hgw : g w ≠ 0 := fun h ↦ hw (by rw [h_slope hz, h, zero_div])
      rw [ite_eq_right hgw, Pi.div_apply, h_slope hz, h_slope (h_zero z hz),
        div_div_div_cancel_right₀ (sub_ne_zero.2 hwz)]
  · refine ((hf z).div (hg z) hz).congr_of_eventuallyEq ?_
    filter_upwards [(hg z).continuousAt.eventually_ne hz] with w hw using ite_eq_right hw

/-- Let g be a section of degree m of C of the form g(z) = (T_uθ)(az), where a ≠ 0, T_u =
`D.twistedTranslate 1 u`, and θ belongs to an arbitrary CM datum D, not necessarily C. A section f
of degree m + k that vanishes at every zero of g is c·g for a section c of degree k. This is stated
with c in any subspace S that contains the sections of degree k, so that a known bound on these
(`New.CMLattice.sections_zero_le_const`, or `New.CMLattice.sections_le_span_monomialSection` in its
induction) can be passed directly. -/
lemma exists_mul_eq_of_mem_sections {e : ℕ} (D : CMLattice e) (u : ℂ) {m k : ℕ}
    {S : Submodule ℂ (ℂ → ℂ)} {f g : ℂ → ℂ} {a : ℂ} (hS : C.sections k ≤ S) (hg : g ∈ C.sections m)
    (hf : f ∈ C.sections (m + k)) (ha : a ≠ 0)
    (hg_eq : g = fun z : ℂ ↦ D.twistedTranslate 1 u D.θ (a * z))
    (h_zero : ∀ z : ℂ, g z = 0 → f z = 0) : ∃ c ∈ S, c * g = f := by
  have h_simple (z : ℂ) (hz : g z = 0) : deriv g z ≠ 0 := by
    simpa only [hg_eq] using D.deriv_twistedTranslate_theta_comp_mul_ne_zero u ha
      (by rwa [hg_eq] at hz)
  obtain ⟨f_diff, f_add⟩ := C.mem_sections_iff.1 hf
  obtain ⟨g_diff, g_add⟩ := C.mem_sections_iff.1 hg
  let c : ℂ → ℂ := fun z : ℂ ↦ if g z = 0 then deriv f z / deriv g z else f z / g z
  have hc : Differentiable ℂ c := differentiable_ite_deriv_div_deriv f_diff g_diff h_simple h_zero
  refine ⟨c, hS (C.mem_sections_iff.2 ⟨hc, fun l hl z ↦ ?_⟩), funext fun z ↦ ?_⟩
  · -- The factors `j ^ (m + k)` and `j ^ m` divide, for the values and for the derivatives.
    set j : ℂ := C.multiplier l * cexp (C.hermitianForm l z + C.hermitianForm l l / 2) with hj
    have hj_ne : j ^ m ≠ 0 :=
      pow_ne_zero m (mul_ne_zero (C.isAppellHumbert_multiplier.ne_zero hl) (exp_ne_zero _))
    have h_div (u v : ℂ) : j ^ (m + k) * u / (j ^ m * v) = j ^ k * (u / v) := by
      rw [pow_add, mul_assoc, mul_div_mul_left _ _ hj_ne, mul_div_assoc]
    have h_iff : g (z + l) = 0 ↔ g z = 0 := by rw [g_add l hl, ← hj, mul_eq_zero_iff_left hj_ne]
    by_cases hz : g z = 0
    · simp only [c, ite_eq_left hz, ite_eq_left (h_iff.2 hz),
        C.deriv_add_of_mem_sections hf hl (h_zero z hz), C.deriv_add_of_mem_sections hg hl hz,
          ← hj, h_div]
    · simp only [c, ite_eq_right hz, ite_eq_right (mt h_iff.1 hz), f_add l hl, g_add l hl,
        ← hj, h_div]
  · -- At a zero of `g` both sides vanish by `h_zero`; elsewhere the quotient is `f z / g z`.
    grind [Pi.mul_apply]

/-- The monomial σ^{2b}·G^c, with G = `New.CMLattice.translatedYThetaCube`, has no factor θ and does
not vanish at the zero −t of θ. -/
lemma monomialSection_neg_t_ne_zero (b c : ℕ) : C.monomialSection (0, b, c) (-C.t) ≠ 0 := by
  -- At `-t`, where `θ` vanishes, the equation of the curve reads
  -- `translatedYThetaCube ^ 2 = σ ^ 6`.
  have G_sq : C.translatedYThetaCube (-C.t) ^ 2 = C.σ (-C.t) ^ 6 := by
    simpa [C.theta_eq_zero_iff.2] using C.translatedYThetaCube_sq_add (-C.t)
  have G_ne : C.translatedYThetaCube (-C.t) ≠ 0 :=
    (pow_ne_zero_iff two_ne_zero).1 (G_sq.trans_ne (by simp [t_notMem]))
  simp [G_ne, t_notMem]

/-- Multiplication by θ takes the span of the monomials θ^a σ^{2b} G^c with c ≤ 1 and
a + 2b + 3c = m into the span of those with c ≤ 1 and a + 2b + 3c = m + 1. -/
lemma mul_theta_mem_span_monomialSection {m : ℕ} {q : ℂ → ℂ}
    (hq : q ∈ span ℂ (C.monomialSection '' spanningExponents m)) :
    q * C.θ ∈ span ℂ (C.monomialSection '' spanningExponents (m + 1)) := by
  refine (map_span_le (LinearMap.mulRight ℂ C.θ) _ _).2 ?_ (mem_map_of_mem hq)
  rintro _ ⟨⟨a, b, c⟩, h_mem, rfl⟩
  exact subset_span ⟨(a + 1, b, c), by grind [mk_mem_spanningExponents],
    by simp [pow_succ, mul_right_comm]⟩

/-- Let Λ be the lattice of `C`, with 2-torsion point t, and put x(z) = ℘(z + t) − ℘(t). A section
of degree m is a theta function for Λ with hermitian form mH and multiplier χ^m. Every section of
degree m is a complex linear combination of the functions θ^a σ^{2b} G^c with c ≤ 1 and
a + 2b + 3c = m, which are the monomials `monomialSection` of the triples in `spanningExponents m`;
here θ = `C.θ`, σ is the sigma function of Λ, and G is the entire function equal to yθ³ off t + Λ.
Off t + Λ such a monomial equals θ^m x^b y^c.

Part of Weierstrass's theorem on elliptic functions, stated for sections: a section of degree m
divided by θ^m is an elliptic function with poles of order at most m on t + Λ, hence a polynomial in
x and y.

This gives the upper bound in Frobenius's dimension formula for theta functions, in one complex
variable and for the lattice of `C` only, as spanning by explicit monomials. -/
lemma sections_le_span_monomialSection (m : ℕ) :
    C.sections m ≤ span ℂ (C.monomialSection '' spanningExponents m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    exact C.sections_zero_le_const.trans (one_le.2 (subset_span ⟨(0, 0, 0), by simp, by simp⟩))
  | one =>
    rw [eq_span_singleton_of_mem_of_finrank_eq_one (S := C.sections 1) finrank_thetaSpace_nsmul
      C.theta_mem (ne_iff.2 ⟨0, by simp⟩), span_singleton_le_iff_mem]
    exact subset_span ⟨(1, 0, 0), by simp, by simp⟩
  | more m _ ih =>
    intro f hf
    -- The monomial `e₀` of degree `m + 2` without a factor `θ` does not vanish at `-t`.
    let e₀ : ℕ × ℕ × ℕ := (0, m / 2 + 1 - m % 2, m % 2)
    have e₀_deg : monomialDeg e₀ = m + 2 := by grind
    have e₀_ne : C.monomialSection e₀ (-C.t) ≠ 0 := C.monomialSection_neg_t_ne_zero _ _
    -- So `g = f - c • monomialSection e₀` vanishes on `-t + Λ`, the zeros of `θ`, and is `θ` times
    -- a section.
    let c : ℂ := f (-C.t) / C.monomialSection e₀ (-C.t)
    let g : ℂ → ℂ := f - c • C.monomialSection e₀
    have hg : g ∈ C.sections (1 + (m + 1)) := by
      rw [add_comm 1]
      exact sub_mem hf (smul_mem _ c (by simpa only [e₀_deg] using C.monomialSection_mem e₀))
    have g_neg_t : g (-C.t) = 0 := by simp [g, c, e₀_ne, -monomialSection]
    have g_zero (z : ℂ) (hz : C.θ z = 0) : g z = 0 := by
      simpa [g_neg_t] using (C.mem_sections_iff.1 hg).2 (z + C.t) (C.theta_eq_zero_iff.1 hz) (-C.t)
    obtain ⟨q, hq_span, hq⟩ :
        ∃ q ∈ span ℂ (C.monomialSection '' spanningExponents (m + 1)), q * C.θ = g :=
      C.exists_mul_eq_of_mem_sections C 0 ih C.theta_mem hg one_ne_zero (by simp) g_zero
    rw [show f = q * C.θ + c • C.monomialSection e₀ by rw [hq, sub_add_cancel]]
    exact add_mem (C.mul_theta_mem_span_monomialSection hq_span)
      (smul_mem _ c (subset_span ⟨e₀, ⟨by lia, e₀_deg⟩, rfl⟩))

end New.CMLattice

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

/-- The Taylor series at `0` of the monomial of `e = (a, b, c)` is
`θ ^ (a + 2 b + 3 c) x ^ b y ^ c`, formed with the Taylor series of `θ`, `x = C.translatedX` and
`y = C.translatedY`. -/
lemma taylorAtZero_monomialSection_eq (e : ℕ × ℕ × ℕ) :
    taylorAtZero (C.monomialSection e) = taylorAtZero C.θ ^ monomialDeg e *
      (taylorAtZero C.translatedX ^ e.2.1 * taylorAtZero C.translatedY ^ e.2.2) := by
  simp (disch := fun_prop) only [C.taylorAtZero_congr (C.monomialSection_eq e), taylorAtZero_mul,
    taylorAtZero_pow]

end New.CMLattice

end FormalCurve
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.GoodReduction
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- The lattice Λ of a CM datum regarded as an 𝒪_K-submodule of ℂ. -/
def CMLattice.latticeModule [PrimeSevenModEight d]
    (C : CMLattice d) : Submodule (𝓞 (QuadField d)) ℂ where
  toAddSubmonoid := C.Λ.1
  smul_mem' y _ hx := C.mul_mem_of_quadInt ⟨y, rfl⟩ hx

/-- The monoid homomorphism (u, 𝔞) ↦ u𝔞 from pairs of a nonzero complex number and a nonzero
fractional ideal of K to 𝓞_K-submodules of ℂ. -/
def QuadField.scaledIdeal (d : ℕ) :
    ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ →* Submodule (𝓞 (QuadField d)) ℂ :=
  MonoidHom.coprod
    -- `u` goes to the span of `u`
    ((Submodule.spanSingleton (𝓞 (QuadField d))).toMonoidHom.comp (Units.coeHom ℂ))
    -- `𝔞` goes to its image in `ℂ`
    (MonoidHom.comp
      ((mapHom (IsScalarTower.toAlgHom (𝓞 (QuadField d)) (QuadField d) ℂ)).comp
        (coeSubmoduleHom (𝓞 (QuadField d))⁰ (QuadField d))).toMonoidHom
      (Units.coeHom _))

variable {C : CMLattice d}
  {x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}

/-- Membership in `u 𝔞`, for `x = (u, 𝔞)`: `z = u y` for some `y` in `𝔞`. -/
lemma QuadField.mem_scaledIdeal {x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}
    {z : ℂ} : z ∈ scaledIdeal d x ↔ ∃ y ∈ x.2.val, (x.1 : ℂ) * (y : QuadField d) = z := by
  simp [scaledIdeal, mem_span_singleton_mul]
/-- For a ℤ-basis b₀, b₁ of a fractional ideal of K = ℚ(√−d) and a nonzero complex number c, the
numbers cb₀, cb₁ are linearly independent over ℝ. -/
lemma QuadField.linearIndependent_mul_basis [PrimeSevenModEight d]
    {𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ} (b : Basis (Fin 2) ℤ 𝔠.1) (c : ℂˣ) :
    LinearIndependent ℝ ![(c * b 0 : ℂ), c * b 1] := by
  -- If `b 0 / b 1` were real, so would be `ω = ω b 1 / b 1`.
  suffices h_not_real : ∀ a : ℝ, (a : ℂ) * b 1 ≠ b 0 by
    simpa [linearIndependent_fin2, b.ne_zero, field] using h_not_real
  intro a ha
  -- the coordinates of `ω b 1`, an element of the ideal, are integers
  obtain ⟨m, n, h_repr⟩ : ∃ m n : ℤ, betaK d • b 1 = m • b 0 + n • b 1 :=
    ⟨_, _, (b.sum_repr (betaK d • b 1)).symm.trans (Fin.sum_univ_two _)⟩
  have h_omega : quadGen d * b 1 = m * b 0 + n * b 1 := by
    have h_two : ((2 : QuadField d) : ℂ) = 2 := map_ofNat (QuadField d).val 2
    simpa [Algebra.smul_def, quadGen, h_two] using
      congrArg (fun y : 𝔠.1 ↦ ((y : QuadField d) : ℂ)) h_repr
  have h_real : quadGen d = m * a + n := mul_right_cancel₀ (b := (b 1 : ℂ))
    (by simp [b.ne_zero]) (by linear_combination h_omega - m * ha)
  simpa [quadGen, NeZero.ne] using congrArg im h_real

/-- If the real part of a is that of ω = (1 + √−d)/2, then multiplication by a/2 does not map a
lattice into itself. -/
lemma QuadField.not_lattice_le_comap_half (L : PeriodPair) {a : ℂ} (ha : a.re = (quadGen d).re) :
    ¬L.lattice ≤ L.lattice.comap (.mulLeft ℤ (a / 2)) := by
  -- If `a / 2` maps the lattice into itself, so does `a / 2 + 1`, and both have integral norm; but
  -- the norms differ by `re a + 1 = 3 / 2`.
  intro h_le
  have h_add_one : ∀ z ∈ L.lattice, (a / 2 + 1) * z ∈ L.lattice := fun z hz ↦ by
    simpa [add_one_mul] using L.lattice.add_mem (h_le hz) hz
  obtain ⟨(N : ℕ), -, hN⟩ := exists_isIsogeny_of_mul_mem_lattice (a := a / 2) fun _ hz ↦ h_le hz
  obtain ⟨(N' : ℕ), -, hN'⟩ := exists_isIsogeny_of_mul_mem_lattice h_add_one
  have h_normSq : (normSq a : ℂ) = 2 ^ 2 * N := by simpa [mul_conj, ne_of_gt, field] using hN
  have h_parity : (2 ^ 2 * N + 2 ^ 2 + 2 : ℂ) = 2 ^ 2 * N' := by
    rw [← h_normSq]
    simpa [mul_conj, ha, quadGen, normSq_add, -map_add, ne_of_gt, field] using hN'
  norm_cast at h_parity
  lia

/-- If `L' = c L` for lattices `L`, `L'` and `c ≠ 0`, then `℘_{L'}(c z) = c⁻² ℘_L(z)`. -/
lemma weierstrassP_mul_eq_of_mul_mem_iff {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x ∈ L.lattice) (z : ℂ) :
    ℘[L'] (c * z) = ℘[L] z * (c ^ 2)⁻¹ := by
  let e : L.lattice ≃ L'.lattice := (Equiv.mulLeft₀ c hc).subtypeEquiv fun x ↦ (hL' x).symm
  have he (l : L.lattice) : (e l : ℂ) = c * l := rfl
  rw [weierstrassP, weierstrassP, ← e.tsum_eq, ← tsum_mul_right]
  exact tsum_congr fun l ↦ by simp [he, ← mul_sub, mul_pow, field]

/-- If `L' = c L` for lattices `L`, `L'` and `c ≠ 0`, then `g₂(L') = c⁻⁴ g₂(L)`. -/
lemma g₂_eq_of_mul_mem_iff {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x ∈ L.lattice) : L'.g₂ = L.g₂ * (c ^ 4)⁻¹ := by
  let e : L.lattice ≃ L'.lattice := (Equiv.mulLeft₀ c hc).subtypeEquiv fun x ↦ (hL' x).symm
  have he (l : L.lattice) : (e l : ℂ) = c * l := rfl
  rw [g₂, g₂, PeriodPair.G, PeriodPair.G, ← e.tsum_eq, mul_assoc, ← tsum_mul_right]
  simp [he, mul_pow, mul_comm]

/-- Every lattice `L` has a point `l` such that neither `ω l / 2` nor `ω̄ l / 2` lies in `L`, where
`ω = (1 + √-d) / 2` is `quadGen d`. -/
lemma exists_mem_lattice_quadGen_mul_half_notMem (L : PeriodPair) :
    ∃ l ∈ L.lattice,
      quadGen d * (l / 2) ∉ L.lattice ∧ starRingEnd ℂ (quadGen d) * (l / 2) ∉ L.lattice := by
  -- A group is not the union of two proper subgroups.
  have h_half : ¬L.lattice ≤ L.lattice.comap (.mulLeft ℤ (quadGen d / 2)) :=
    not_lattice_le_comap_half L rfl
  have h_half_conj : ¬L.lattice ≤ L.lattice.comap (.mulLeft ℤ (starRingEnd ℂ (quadGen d) / 2)) :=
    not_lattice_le_comap_half L (conj_re (quadGen d))
  simpa [not_subset, mul_comm_div] using
    AddSubgroupClass.subset_union.not.2 (not_or_intro h_half h_half_conj)

/-- For `d` a prime ≡ 7 mod 8 and `K = ℚ(√-d)`, every nonzero fractional ideal 𝔠 of K has a multiple
u𝔠, u ∈ ℂ^×, that is the lattice of a CM datum. Such a datum is a lattice stable under 𝓞_K with a
point t of order two such that ℘''(t) = 2 and ωt, ω̄t are not in it, where ω = (1 + √-d)/2, together
with a square root of 12℘(t). -/
lemma QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal [PrimeSevenModEight d]
    (𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ) :
    ∃ (C : CMLattice d) (u : ℂˣ), latticeModule C = scaledIdeal d (u, 𝔠) := by
  -- `𝔠` is a lattice `L 1` in `ℂ`. Neither `ω / 2` nor `ω̄ / 2` preserves it, so some `t = l / 2`,
  -- `l ∈ L 1`, has `ω t, ω̄ t ∉ L 1`. Then `℘''(t) ≠ 0`, and scaling the lattice makes
  -- `℘''(t) = 2`.
  have b : Basis (Fin 2) ℤ 𝔠.1 :=
    finBasisOfFinrankEq ℤ 𝔠 (by rw [fractionalIdeal_rank, rank, finrank_eq_two])
  let L (c : ℂˣ) : PeriodPair := ⟨c * b 0, c * b 1, linearIndependent_mul_basis b c⟩
  have mem_iff (c : ℂˣ) (z : ℂ) : z ∈ (L c).lattice ↔ z ∈ scaledIdeal d (c, 𝔠) := by
    trans ∃ y : 𝔠.1, (c : ℂ) * y = z
    · refine mem_lattice.trans (.trans ?_ b.equivFun.symm.surjective.exists.symm)
      simp [L, field, Fin.exists_fin_succ_pi]
    · simp [mem_scaledIdeal]
  have h_smul (c : ℂˣ) (y : 𝓞 (QuadField d)) (z : ℂ) (hz : z ∈ (L c).lattice) :
      y • z ∈ (L c).lattice := (mem_iff c _).2 (smul_mem _ y ((mem_iff c z).1 hz))
  obtain ⟨l, hl, h_om, h_conj⟩ := exists_mem_lattice_quadGen_mul_half_notMem (d := d) (L 1)
  -- `ω` is the image of the integer `betaK d`, so with `t` also `ω t` would be in the lattice.
  have ht : l / 2 ∉ (L 1).lattice := fun h ↦ h_om (h_smul 1 (betaK d) _ h)
  -- `℘''(t) / 2 = 3 ℘(t)² - g₂ / 4 ≠ 0`, as `℘(t)` is a simple root of the cubic `4x³ - g₂x - g₃`.
  -- Scaling by a fourth root `c` of this number makes `℘''(t) = 2`.
  obtain ⟨c, hc⟩ : ∃ c, c ^ 4 = 3 * ℘[L 1] (l / 2) ^ 2 - (L 1).g₂ / 4 :=
    IsSepClosed.exists_pow_nat_eq _ 4
  have h_ne : 3 * ℘[L 1] (l / 2) ^ 2 - (L 1).g₂ / 4 ≠ 0 := by
    have h_cubic : 4 * ℘[L 1] (l / 2) ^ 3 - (L 1).g₂ * ℘[L 1] (l / 2) - (L 1).g₃ = 0 := by
      rw [← (L 1).derivWeierstrassP_sq _ ht,
        (derivWeierstrassP_eq_zero_iff (L 1) ht).2 (by rwa [add_halves]), zero_pow two_ne_zero]
    -- a common root of the cubic and its derivative `12 x² - g₂` would kill its discriminant
    grind [weierstrass_disc_ne_zero (L 1)]
  lift c to ℂˣ using (ne_zero_pow four_ne_zero (hc.trans_ne h_ne)).isUnit
  -- The lattice, `℘` and `g₂` scale with `c`.
  have h_mem (z : ℂ) : c * z ∈ (L c).lattice ↔ z ∈ (L 1).lattice := by
    simp [mem_iff, mem_scaledIdeal]
  have h_g₂_eq : (L c).g₂ = 12 * ℘[L c] (c * (l / 2)) ^ 2 - 4 := by
    rw [g₂_eq_of_mul_mem_iff c.ne_zero h_mem, weierstrassP_mul_eq_of_mul_mem_iff c.ne_zero h_mem]
    grind [c.ne_zero]
  let C : CMLattice d :=
    { periodPair := L c
      t := c * (l / 2)
      a₁ := (12 * ℘[L c] (c * (l / 2))) ^ (2⁻¹ : ℂ)
      g₂_eq := h_g₂_eq
      mul_mem_of_quadInt := by
        rintro _ _ ⟨y, rfl⟩
        exact h_smul c y
      two_t_mem := by rwa [← mul_add, add_halves, h_mem]
      t_notMem := (h_mem _).not.2 ht
      quadGen_mul_t_notMem := by simp [mul_left_comm _ (c : ℂ), h_mem, h_om, h_conj]
      a₁_sq := cpow_ofNat_inv_pow _ 2 }
  exact ⟨C, c, Submodule.ext (mem_iff c)⟩

variable [PrimeSevenModEight d]

/-- The lattice of a CM datum is `u 𝔞` for some `u` in `ℂˣ` and nonzero fractional ideal `𝔞`. -/
lemma CMLattice.exists_latticeModule_eq_scaledIdeal (C : CMLattice d) :
    ∃ x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ,
      latticeModule C = scaledIdeal d x := by
  -- Write `ω ω₂ = m ω₁ + n ω₂`. Then `ω₂ = ω₁ * (m / (ω - n))`, so the lattice is `ω₁` times the
  -- fractional ideal spanned by `1` and `m / (ω - n)`.
  obtain ⟨m, n, hmn⟩ : ∃ m n : ℤ, m * C.ω₁ + n * C.ω₂ = quadGen d * C.ω₂ :=
    mem_lattice.1 (C.mul_mem_of_quadInt quadGen_mem_quadInt C.ω₂_mem_lattice)
  have hn : quadGen d ≠ n := by simp [quadGen, Complex.ext_iff, NeZero.ne]
  have hω₂ : C.ω₁ * (m / (quadGen d - n)) = C.ω₂ := by grind
  have hω₁ : C.ω₁ ≠ 0 := C.indep.ne_zero 0
  use (.mk0 C.ω₁ hω₁, .mk0 (spanFinset _ {1, m / ((betaK d).1 - n)} id) (by simp))
  have h_span : latticeModule C = span (𝓞 (QuadField d)) {C.ω₁, C.ω₂} :=
    C.latticeModule.span_eq.symm.trans (span_span_of_tower ..)
  have h_coe : (((betaK d).1 : QuadField d) : ℂ) = quadGen d := rfl
  rw [h_span, ← hω₂]
  simp [scaledIdeal, map_span, span_mul_span, h_coe, Set.image_pair]

/-- For a nonzero fractional ideal `𝔠` and a CM datum with lattice `Λ`, some multiple `u 𝔠 Λ`,
`u` in `ℂˣ`, is the lattice of a CM datum. -/
lemma CMLattice.exists_latticeModule_eq_scaledIdeal_mul
    (𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ) (C : CMLattice d) :
    ∃ (D : CMLattice d) (u : ℂˣ), latticeModule D = scaledIdeal d (u, 𝔠) * latticeModule C := by
  -- if `C` has the lattice `Λ = v 𝔞` and `D` the lattice `u 𝔠 𝔞`, the latter is `(u / v) 𝔠 Λ`
  obtain ⟨⟨v, 𝔞⟩, hC⟩ := C.exists_latticeModule_eq_scaledIdeal
  obtain ⟨D, u, hD⟩ := QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (𝔠 * 𝔞)
  exact ⟨D, u / v, by simp [hC, hD, ← map_mul]⟩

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

lemma mem_quadInt_of_eq_quadGen_or_conj (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    b ∈ quadInt d := by
  obtain rfl | rfl := hb
  exacts [quadGen_mem_quadInt, conj_mem_quadInt quadGen_mem_quadInt]

/-- The lattice of `C` is a multiple of a fractional ideal in the class `𝒞`. -/
def IsInClass (𝒞 : ClassGroup (𝓞 (QuadField d))) : Prop :=
  ∃ (c : ℂˣ) (𝔞 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ),
    ClassGroup.mk (QuadField d) 𝔞 = 𝒞 ∧ C.latticeModule = scaledIdeal d (c, 𝔞)

end CMLattice

end New

end GoodReduction

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.ConjugateCurve
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.CMLattice end GRHReadable.New.CMLattice
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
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

namespace New

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.New.CMLattice _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.Submodule

variable {d d' : ℕ}

variable {C : CMLattice d} (σ : ℂ ≃+* ℂ) {C' : CMLattice d'}

/-- For CM lattices `C`, `C'` and a ring automorphism `σ` of `ℂ` with `C'.a₁ = σ C.a₁`, the Taylor
series at 0 of `C'.translatedX` and `C'.translatedY` are obtained from those of `C` by applying `σ`
to the coefficients. Here `translatedX` is x(z) = ℘(z + t) − ℘(t) and `translatedY` is
y(z) = ½(℘′(z + t) − a₁x(z)), with ℘ the Weierstrass function of the lattice and `t` its point of
order two. -/
lemma map_taylorAtZero_translatedX_and_translatedY (ha₁ : C'.a₁ = σ C.a₁) :
    (taylorAtZero C.translatedX).map ↑σ = taylorAtZero C'.translatedX ∧
    (taylorAtZero C.translatedY).map ↑σ = taylorAtZero C'.translatedY := by
  -- Both pairs vanish at `0` and solve the same system `x' = 2y + a₁x`, `y' = 1 + 3x² - a₁y`, so
  -- they agree. For the induction on the coefficient allow an arbitrary factor `a`: by the product
  -- rule the derivatives of `a x`, `a y` are combinations of 1, `x`, `y`, `x²` with such factors.
  have h_coeff (n : ℕ) (a : ℂ⟦X⟧) :
      coeff n (a * taylorVia ↑σ C.translatedX) = coeff n (a * taylorVia (.id ℂ) C'.translatedX) ∧
      coeff n (a * taylorVia ↑σ C.translatedY) =
        coeff n (a * taylorVia (.id ℂ) C'.translatedY) := by
    induction n generalizing a with
    | zero => simp [translatedX]
    | succ n ih =>
      have h_succ (f : ℂ⟦X⟧) : coeff (n + 1) f = coeff n (d⁄dX ℂ f) / (n + 1) :=
        eq_div_of_mul_eq (by norm_cast) (coeff_derivative f n).symm
      have h_wp {e : ℕ} (B : CMLattice e) (ι : ℂ →+* ℂ) :
          d⁄dX ℂ (a * taylorVia ι B.translatedX) = 2 * a * taylorVia ι B.translatedY +
            (d⁄dX ℂ a + a * PowerSeries.C (ι B.a₁)) * taylorVia ι B.translatedX := by
        simp only [Derivation.leibniz, derivative_taylorVia_translatedX, smul_eq_mul]
        ring
      have h_y {e : ℕ} (B : CMLattice e) (ι : ℂ →+* ℂ) :
          d⁄dX ℂ (a * taylorVia ι B.translatedY) = a + 3 * a * taylorVia ι B.translatedX ^ 2 +
            (d⁄dX ℂ a - a * PowerSeries.C (ι B.a₁)) * taylorVia ι B.translatedY := by
        simp only [Derivation.leibniz, derivative_taylorVia_translatedY, smul_eq_mul]
        ring
      -- The induction hypothesis, used once for each factor, also covers `x²`.
      have h_sq (b : ℂ⟦X⟧) : coeff n (b * taylorVia ↑σ C.translatedX ^ 2) =
          coeff n (b * taylorVia (.id ℂ) C'.translatedX ^ 2) := by
        rw [sq, ← mul_assoc, (ih _).1, mul_right_comm, (ih _).1, sq, ← mul_assoc]
      have hσ_a₁ : (σ : ℂ →+* ℂ) C.a₁ = RingHom.id ℂ C'.a₁ := ha₁.symm
      constructor
      · rw [h_succ, h_succ, h_wp, h_wp, map_add, map_add, hσ_a₁, (ih _).2, (ih _).1]
      · rw [h_succ, h_succ, h_y, h_y, map_add, map_add, map_add, map_add, hσ_a₁, h_sq, (ih _).2]
  simpa [PowerSeries.ext_iff, forall_and] using fun n ↦ h_coeff n 1

/-- Let the invariant `a₁` of the CM datum `C'` be the conjugate of that of `C` by the automorphism
`σ` of `ℂ`. For exponents `j = (a, b, c)`, the Taylor series of the monomial section
`θ' ^ a * (C'.σ ^ 2) ^ b * C'.translatedYThetaCube ^ c` of `C'` is the conjugate of the series of
that of `C` times `(θ' / σ θ) ^ (a + 2 b + 3 c)`, where `θ' / σ θ` is `New.thetaQuotient`. -/
lemma taylorAtZero_monomialSection (ha₁ : C'.a₁ = σ C.a₁) (j : ℕ × ℕ × ℕ) :
    taylorAtZero (C'.monomialSection j) =
      thetaQuotient C σ C' ^ monomialDeg j * taylorVia σ (C.monomialSection j) := by
  obtain ⟨hx, hy⟩ := map_taylorAtZero_translatedX_and_translatedY σ ha₁
  have hθ : thetaQuotient C σ C' * taylorVia σ C.θ = taylorAtZero C'.θ := by
    simp [thetaQuotient, mul_assoc, PowerSeries.inv_mul_cancel]
  simp only [taylorVia] at hθ ⊢
  rw [taylorAtZero_monomialSection_eq, taylorAtZero_monomialSection_eq, map_mul, map_mul, map_pow,
    map_pow, map_pow, hx, hy, ← hθ, mul_pow, mul_assoc]

/-- The case `θ' z = 0` of `exists_conjugate_point`: if `z` is congruent to the point `t` of `C'`,
the values at `z` of `θ'`, `C'.σ ^ 2` and of the entire function `translatedYThetaCube` = `yθ'³` are
`μ`, `μ²`, `μ³` times the `σ`-conjugates of those of `C` at its point `t`, for some `μ ≠ 0`. -/
lemma exists_conjugate_factor_of_mem {z : ℂ} (hz : z + C'.t ∈ C'.Λ) :
    ∃ μ ≠ (0 : ℂ),
      C'.θ z = μ * σ (C.θ C.t) ∧
      C'.σ z ^ 2 = μ ^ 2 * σ (C.σ C.t ^ 2) ∧
      C'.translatedYThetaCube z = μ ^ 3 * σ (C.translatedYThetaCube C.t) := by
  -- `C'.θ` vanishes at `z` and `C.θ` at `C.t`, where the curve equation
  -- `translatedYThetaCube_sq_add` reads `translatedYThetaCube² = C.σ⁶ ≠ 0`, and likewise for `C'`.
  have hθz : C'.θ z = 0 := by simpa
  have hθt : C.θ C.t = 0 := by simp [C.two_t_mem]
  have h_z : C'.translatedYThetaCube z ^ 2 = C'.σ z ^ 6 := by
    simpa [hθz] using C'.translatedYThetaCube_sq_add z
  have h_t : σ (C.translatedYThetaCube C.t) ^ 2 = σ (C.σ C.t) ^ 6 := by
    simpa [hθt] using congrArg σ (C.translatedYThetaCube_sq_add C.t)
  have hσz : C'.σ z ≠ 0 := by grind [sigma_eq_zero_iff, t_notMem, add_mem_cancel_left]
  have hσt : σ (C.σ C.t) ≠ 0 := by simp [sigma_eq_zero_iff, C.t_notMem]
  have hGt : σ (C.translatedYThetaCube C.t) ≠ 0 := fun h ↦ hσt (by simpa [h] using h_t.symm)
  -- With `r`, `q` the ratios of the values of `translatedYThetaCube` and of the sigma functions,
  -- `r² = q⁶`; so `μ = r / q²` has `μ² = q²` and `μ³ = r`.
  set r : ℂ := C'.translatedYThetaCube z / σ (C.translatedYThetaCube C.t) with hr
  set q : ℂ := C'.σ z / σ (C.σ C.t) with hq
  have h_ratio : r ^ 2 = q ^ 6 := by rw [div_pow, div_pow, h_z, h_t]
  have hμ₂ : (r / q ^ 2) ^ 2 = q ^ 2 := by simp [div_pow, h_ratio, field]
  have hμ₃ : (r / q ^ 2) ^ 3 = r := by simp [pow_succ _ 2, hμ₂, field]
  have hq₀ : q ≠ 0 := div_ne_zero hσz hσt
  refine ⟨r / q ^ 2, fun h ↦ hq₀ (by simpa [h] using hμ₂.symm),
    by simp [hθz, hθt], ?_, by rw [hμ₃, hr, div_mul_cancel₀ _ hGt]⟩
  rw [hμ₂, map_pow, ← mul_pow, hq, div_mul_cancel₀ _ hσt]

/-- The case `θ' z ≠ 0` of `exists_conjugate_point`, where `θ'` is the theta function `C'.θ`: let
`σ` be an automorphism of `ℂ`, let `C`, `C'` be CM lattices with `C'.a₁ = σ C.a₁`, and let `z`
satisfy `z + C'.t ∉ C'.Λ`, i.e. `z` is not congruent to the point `t` of order two of `C'`. Then for
some `u` and some `μ ≠ 0`, the values at `z` of `C'.θ`, `C'.σ ^ 2` (the sigma function squared) and
`C'.translatedYThetaCube` (equal to `yθ³` off `t + Λ`, with `y` = `translatedY`) are `μ`, `μ²`, `μ³`
times the `σ`-images of the corresponding values for `C` at `u`. -/
lemma exists_conjugate_point_of_notMem (ha₁ : C'.a₁ = σ C.a₁) {z : ℂ} (hz : z + C'.t ∉ C'.Λ) :
    ∃ u : ℂ, ∃ μ ≠ (0 : ℂ),
      C'.θ z = μ * σ (C.θ u) ∧
      C'.σ z ^ 2 = μ ^ 2 * σ (C.σ u ^ 2) ∧
      C'.translatedYThetaCube z = μ ^ 3 * σ (C.translatedYThetaCube u) := by
  -- Pull the point `(x, y)(z)` of the cubic of `C'` back by `σ`; it lies on the cubic of `C`.
  -- In Weierstrass coordinates `(℘, ℘')` it is the image of some `w`; take `u = w - C.t`.
  obtain ⟨w, hw, hwx, hwy⟩ :
      ∃ w ∉ C.Λ,
        ℘[C.periodPair] w = σ.symm (C'.translatedX z) + ℘[C.periodPair] C.t ∧
        ℘'[C.periodPair] w = σ.symm (℘'[C'.periodPair] (z + C'.t)) := by
    apply C.exists_weierstrassP_eq_of_cubic
    have h_curve : σ.symm (C'.translatedY z) ^ 2 +
        C.a₁ * σ.symm (C'.translatedX z) * σ.symm (C'.translatedY z) =
          σ.symm (C'.translatedX z) ^ 3 + σ.symm (C'.translatedX z) := by
      simpa [ha₁] using congrArg σ.symm (C'.weierstrass_equation hz)
    simp only [translatedY, ha₁, map_div₀, map_sub, map_mul, map_ofNat,
      RingEquiv.symm_apply_apply] at h_curve
    -- Express `g₂` and `g₃` through `a₁` and `℘(t)`.
    grind [CMLattice, g₂_eq, g₃_eq]
  -- By `sigma_sq_eq_and_translatedYThetaCube_eq`, `C.σ ^ 2 = xθ²` and `translatedYThetaCube = yθ³`
  -- at `u`, likewise for `C'` at `z`, and `x`, `y` are conjugate there.
  have hθz : C'.θ z ≠ 0 := by simpa using hz
  have hθu : σ (C.θ (w - C.t)) ≠ 0 := by simpa using hw
  have hx : σ (C.translatedX (w - C.t)) = C'.translatedX z := by simp [translatedX, hwx]
  have hy : σ (C.translatedY (w - C.t)) = C'.translatedY z := by
    simp [translatedY, hx, hwy, ha₁, map_ofNat]
  obtain ⟨hσ_z, hG_z⟩ := C'.sigma_sq_eq_and_translatedYThetaCube_eq z hz
  obtain ⟨hσ_u, hG_u⟩ := C.sigma_sq_eq_and_translatedYThetaCube_eq (w - C.t) (by simpa using hw)
  exact ⟨w - C.t, C'.θ z / σ (C.θ (w - C.t)), div_ne_zero hθz hθu, (div_mul_cancel₀ _ hθu).symm,
    by simp [hσ_z, hσ_u, hx, field], by simp [hG_z, hG_u, hy, field]⟩

/-- Let the invariant `a₁` of the CM datum `C'` be the `σ`-conjugate of that of `C`. A point `z` of
`C'` has a matching point `u` of `C`: the values at `z` of the generators `θ'` (the theta function
of `C'`), `C'.σ ^ 2` (the square of the sigma function of the lattice) and `C'.translatedYThetaCube`
(the entire function `yθ'³`) are the conjugates of the values at `u` of those of `C`, up to factors
`μ`, `μ²`, `μ³` with `μ ≠ 0`. If `θ'` vanishes at `z`, then `u` is the point `t` of order two
of `C`. -/
lemma exists_conjugate_point (ha₁ : C'.a₁ = σ C.a₁) (z : ℂ) :
    ∃ u : ℂ, ∃ μ ≠ (0 : ℂ),
      (C'.θ z = 0 → u = C.t) ∧
      C'.θ z = μ * σ (C.θ u) ∧
      C'.σ z ^ 2 = μ ^ 2 * σ (C.σ u ^ 2) ∧
      C'.translatedYThetaCube z = μ ^ 3 * σ (C.translatedYThetaCube u) := by
  by_cases hz : z + C'.t ∈ C'.Λ
  · obtain ⟨μ, hμ, h_values⟩ := exists_conjugate_factor_of_mem (C := C) σ hz
    exact ⟨C.t, μ, hμ, fun _ ↦ rfl, h_values⟩
  · obtain ⟨u, μ, hμ, h_values⟩ := exists_conjugate_point_of_notMem σ ha₁ hz
    exact ⟨u, μ, hμ, fun hθ ↦ absurd (C'.theta_eq_zero_iff.1 hθ) hz, h_values⟩

/-- If the invariant `a₁` of `C'` is the `σ`-conjugate of that of `C`, a point `z` of `C'` has a
matching point `u` of `C` and a factor `μ ≠ 0`: every section `f` of degree `m` of `C` (a theta
function for its lattice) has a conjugate section `g` of `C'`, with Taylor series
`(θ' / σ θ) ^ m * σ f`, where `θ' / σ θ` is `New.thetaQuotient`, and value `g z = μ ^ m * σ (f u)`.
If `θ'` vanishes at `z`, then `u` is the point `t` of order two of `C`. -/
lemma exists_conjugate_section (ha₁ : C'.a₁ = σ C.a₁) (z : ℂ) :
    ∃ u : ℂ, ∃ μ ≠ (0 : ℂ),
      (C'.θ z = 0 → u = C.t) ∧
      ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ C.sections m → ∃ g ∈ C'.sections m,
        taylorAtZero g = thetaQuotient C σ C' ^ m * taylorVia σ f ∧ g z = μ ^ m * σ (f u) := by
  obtain ⟨u, μ, hμ, hu, hθ, hσ, hG⟩ := exists_conjugate_point σ ha₁ z
  refine ⟨u, μ, hμ, hu, fun {m f} hf ↦ ?_⟩
  -- Sections are spanned by monomials; differentiability is carried along for `taylorAtZero`.
  suffices h_both : Differentiable ℂ f ∧ ∃ g ∈ C'.sections m,
      taylorAtZero g = thetaQuotient C σ C' ^ m * taylorVia σ f ∧ g z = μ ^ m * σ (f u) from
    h_both.2
  replace hf := C.sections_le_span_monomialSection m hf
  induction hf using span_induction with
  | mem f hf =>
    obtain ⟨j, ⟨-, rfl⟩, rfl⟩ := hf
    refine ⟨C.differentiable_monomialSection j, C'.monomialSection j, C'.monomialSection_mem j,
      taylorAtZero_monomialSection σ ha₁ j, ?_⟩
    simp [monomialSection, hθ, hσ, hG, pow_add, mul_pow, pow_mul', field]
  | zero => exact ⟨by fun_prop, 0, by simp, by simp [Pi.zero_def, taylorVia]⟩
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨hf₁_diff, g₁, hg₁, hg₁_ser, hg₁_val⟩ := ih₁
    obtain ⟨hf₂_diff, g₂, hg₂, hg₂_ser, hg₂_val⟩ := ih₂
    have hg₁_diff : Differentiable ℂ g₁ := hg₁.1
    have hg₂_diff : Differentiable ℂ g₂ := hg₂.1
    refine ⟨by fun_prop, g₁ + g₂, add_mem hg₁ hg₂, ?_, by simp [mul_add, hg₁_val, hg₂_val]⟩
    simp (disch := fun_prop) [Pi.add_def, taylorVia, mul_add, hg₁_ser, hg₂_ser]
  | smul c f _ ih =>
    obtain ⟨hf_diff, g, hg, hg_ser, hg_val⟩ := ih
    have hg_diff : Differentiable ℂ g := hg.1
    refine ⟨by fun_prop, σ c • g, smul_mem _ _ hg, ?_, by simp [mul_left_comm, hg_val]⟩
    simp (disch := fun_prop) [Pi.smul_def, taylorVia, mul_left_comm, hg_ser]

end New

section ConjugateCurve

namespace New

open _root_.GRHReadable.New.CMLattice _root_.GRHReadable.PowerSeries _root_.PowerSeries

variable {d d' : ℕ} {C D : CMLattice d} {a : ℂ} [PrimeSevenModEight d] (σ : Gal(ℂ/QuadField d))

/-! ### Conjugate isogenies -/

/-- Let `σ` be an automorphism of `ℂ` over `ℚ(√-d)`, with `d` a prime `≡ 7 (mod 8)`. Let `a` be an
isogeny from `C` to `D` of degree `N`, that is `a Λ_C ⊆ Λ_D` and `|a|² area C = N area D`. Let `C'`,
`D'` be CM data for any `d'` whose invariants `a₁` (square roots of `12 ℘(t)`) are the
`σ`-conjugates of those of `C`, `D`. There are sections `A`, `B` of `C'` (theta functions for its
lattice) of degrees `2 N`, `N`, corresponding to the sections `D.σ (a * z) ^ 2` and `D.θ (a * z)` of
`C`. They have the values 0 and 1 at 0. `A` vanishes at the point `t` of order two of `C'` only if
`a` takes the point `t` of `C` to a period of `D`. The series of `B` is `(θ' / σ θ) ^ N` (see
`New.thetaQuotient`) times the conjugate series of `D.θ (a * z)`. And `A / B ^ 2` is
`D'.σ ^ 2 / D'.θ ^ 2` taken at `σ a * z`. -/
lemma exists_conj_isogeny_sections {C' D' : CMLattice d'} {N : ℕ} (hC : C'.a₁ = σ C.a₁)
    (hD : D'.a₁ = σ D.a₁) (ha : C.IsIsogeny D.periodPair a N) :
    ∃ A ∈ C'.sections (2 * N), ∃ B ∈ C'.sections N,
      A 0 = 0 ∧
      B 0 = 1 ∧
      (A C'.t = 0 → a * C.t ∈ D.Λ) ∧
      taylorAtZero B = thetaQuotient C σ C' ^ N * taylorVia σ (fun z : ℂ ↦ D.θ (a * z)) ∧
      ∀ z : ℂ, A z * D'.θ (σ a * z) ^ 2 = D'.σ (σ a * z) ^ 2 * B z ^ 2 := by
  -- `transport` sends a section `f` of degree `m` of `C` to a section `g` of `C'` with series
  -- `thetaQuotient C σ C' ^ m * σ f` and value `g C'.t = μ ^ m * σ (f u)`; `hu` gives `u = C.t`.
  obtain ⟨u, μ, hμ, hu, transport⟩ := exists_conjugate_section σ hC C'.t
  obtain rfl : u = C.t := hu (C'.theta_eq_zero_iff.2 C'.two_t_mem)
  have h_transport (j : ℕ × ℕ × ℕ) : ∃ g ∈ C'.sections (monomialDeg j * N),
      taylorAtZero g = thetaQuotient C σ C' ^ (monomialDeg j * N) *
        taylorVia σ (fun z ↦ D.monomialSection j (a * z)) ∧
      g C'.t = μ ^ (monomialDeg j * N) * σ (D.monomialSection j (a * C.t)) :=
    transport (C.comp_mul_mem_sections ha (D.monomialSection_mem j))
  obtain ⟨A, hA, hA_ser, hA_t⟩ := h_transport (0, 1, 0)
  obtain ⟨B, hB, hB_ser, -⟩ := h_transport (1, 0, 0)
  have hA_diff : Differentiable ℂ A := hA.1
  have hB_diff : Differentiable ℂ B := hB.1
  -- Both sides are entire; in their Taylor series the powers of `thetaQuotient` agree.
  have h_fun : (fun z ↦ A z * D'.monomialSection (1, 0, 0) (σ a * z) ^ 2) =
      fun z ↦ D'.monomialSection (0, 1, 0) (σ a * z) * B z ^ 2 := by
    refine eq_of_taylorAtZero_eq (by fun_prop) (by fun_prop) ?_
    simp (disch := fun_prop) [hA_ser, hB_ser, taylorAtZero_monomialSection σ hD, ← rescale_map,
      taylorVia, monomialDeg]
    ring
  refine ⟨A, hA, B, by simpa [monomialDeg] using hB, ?_, ?_, fun h_zero ↦ ?_, ?_, fun z ↦ ?_⟩
  · -- The value at 0 is the constant coefficient.
    simpa [thetaQuotient, monomialSection] using congrArg constantCoeff hA_ser
  · simpa [thetaQuotient, monomialSection] using congrArg constantCoeff hB_ser
  · -- Here `0 = μ ^ (2 * N) * σ (D.σ (a * C.t) ^ 2)`, and `D.σ` vanishes only at periods.
    simpa [h_zero, hμ, monomialSection] using hA_t
  · simpa [monomialSection, monomialDeg] using hB_ser
  · simpa [monomialSection] using congrFun h_fun z

/-- Let `a` be an isogeny of degree `N` from `C` to `D` (it maps periods to periods and
`a * conj a * area C = N * area D`), and let the invariants `a₁` of `C'`, `D'` be the
`σ`-conjugates of those of `C`, `D`, for `σ` an automorphism of `ℂ` over `ℚ(√-d)`. Then `σ a`
takes periods of `C'` to periods of `D'`. -/
lemma conj_isogeny_mul_mem_lattice {C' D' : CMLattice d'} {N : ℕ} (hC : C'.a₁ = σ C.a₁)
    (hD : D'.a₁ = σ D.a₁) (ha : C.IsIsogeny D.periodPair a N) {l : ℂ} (hl : l ∈ C'.Λ) :
    σ a * l ∈ D'.Λ := by
  -- `hA_per`, `hB_per` are the quasi-periodicity of the sections `A`, `B` of `C'`.
  obtain ⟨A, ⟨-, hA_per⟩, B, ⟨-, hB_per⟩, hA_zero, hB_zero, -, -, h_quot⟩ :=
    exists_conj_isogeny_sections σ hC hD ha
  -- On the lattice of `C'`, `A` vanishes and `B` does not, so `D'.σ (σ a * l) = 0`.
  have hA_l : A l = 0 := by simpa [hA_zero] using hA_per l hl 0
  have hB_l : B l ≠ 0 := by
    rw [← zero_add l, hB_per l hl 0]
    simp [hB_zero, C'.isAppellHumbert_multiplier.ne_zero hl]
  exact sigma_eq_zero_iff.1 (by simpa [hA_l, hB_l] using h_quot l)

/-- Let `a` be an isogeny of degree `N` from `C` to `D`, and let the invariants `a₁` of `C'`, `D'`
be the `σ`-conjugates of those of `C`, `D`. If `σ a` takes the point `t` of order two of `C'` to a
period of `D'`, then `a` takes the point `t` of `C` to a period of `D`. -/
lemma mul_t_mem_of_conj_isogeny_mul_t_mem {C' D' : CMLattice d'} {N : ℕ}
    (hC : C'.a₁ = σ C.a₁) (hD : D'.a₁ = σ D.a₁) (ha : C.IsIsogeny D.periodPair a N)
    (ht : σ a * C'.t ∈ D'.Λ) :
    a * C.t ∈ D.Λ := by
  obtain ⟨A, -, B, -, -, -, hA_t, -, h_quot⟩ := exists_conj_isogeny_sections σ hC hD ha
  -- At the period `σ a * C'.t` the function `D'.σ` vanishes and `D'.θ` does not.
  have hθ_ne : D'.θ (σ a * C'.t) ≠ 0 := by
    simp [theta_eq_zero_iff, add_mem_cancel_left ht, D'.t_notMem]
  have hA_zero : A C'.t = 0 := by simpa [hθ_ne, sigma_eq_zero_iff.2 ht] using h_quot C'.t
  exact hA_t hA_zero

omit [PrimeSevenModEight d] in
/-- An automorphism of `ℂ` over `K` fixes the elements of `quadInt d`, the image of `𝓞_K` in `ℂ`. -/
@[simp, grind]
lemma map_eq_self_of_mem_quadInt (ha : a ∈ quadInt d) : σ a = a := by
  obtain ⟨x, rfl⟩ := ha
  exact σ.commutes (x : QuadField d)

/-! ### The conjugate CM datum -/

namespace CMLattice

variable (C)

/-- Let `d` be a prime `≡ 7 (mod 8)` and `K = ℚ(√-d)`. A CM datum is a lattice stable under `𝓞 K`
with a point `t` of order two such that neither `ω t` nor `ω̄ t` lies in it (`ω = (1 + √-d)/2`),
scaled so `℘''(t) = 2`, and with a square root `a₁` of `12 ℘(t)`. For a CM datum `C` and an
automorphism `σ` of `ℂ` over `K`, every lattice `L` whose invariants are `σ C.g₂` and `σ C.g₃`
carries a CM datum whose `a₁` is `σ C.a₁`. -/
lemma exists_galConjugate_of_g₂_g₃ (L : PeriodPair) (hg₂ : L.g₂ = σ C.g₂) (hg₃ : L.g₃ = σ C.g₃) :
    ∃ C' : CMLattice d, C'.periodPair = L ∧ C'.a₁ = σ C.a₁ := by
  -- Take the point `t` of order two of `L` at which `℘` has the conjugate value.
  obtain ⟨t, ht, ht_wp, ht_wp'⟩ : ∃ t ∉ L.lattice,
      L.weierstrassP t = σ (C.weierstrassP C.t) ∧ L.derivWeierstrassP t = 0 :=
    L.exists_weierstrassP_eq_of_cubic _ 0 (by grind [g₃_eq, map_ofNat])
  -- For `d = 0` no complex multiplication is asked, so this is already a datum `D : CMLattice 0`.
  have h_g₂ : L.g₂ = 12 * L.weierstrassP t ^ 2 - 4 := by simp [hg₂, g₂_eq, ht_wp, map_ofNat]
  have h_two : t + t ∈ L.lattice := by simpa [← derivWeierstrassP_eq_zero_iff, ht] using ht_wp'
  have h_sq : σ C.a₁ ^ 2 = 12 * L.weierstrassP t := by simp [← map_pow, a₁_sq, ht_wp, map_ofNat]
  let D : CMLattice 0 :=
    { periodPair := L, t, a₁ := σ C.a₁, g₂_eq := h_g₂, two_t_mem := h_two, t_notMem := ht
      a₁_sq := h_sq
      mul_mem_of_quadInt := fun {h₀} ↦ absurd rfl h₀.out
      quadGen_mul_t_notMem := fun {h₀} ↦ absurd rfl h₀.out }
  -- Conjugating the endomorphisms `a ∈ quadInt d` of `C`, which `σ` fixes, supplies the rest.
  have h_end {a : ℂ} (ha : a ∈ quadInt d) :
      (∀ l ∈ L.lattice, a * l ∈ L.lattice) ∧ (a * t ∈ L.lattice → a * C.t ∈ C.Λ) := by
    obtain ⟨N, hN⟩ := exists_isIsogeny_of_mul_mem_lattice (C.mul_mem_of_quadInt ha)
    have h_per (l : ℂ) (hl : l ∈ D.Λ) : σ a * l ∈ D.Λ :=
      conj_isogeny_mul_mem_lattice σ rfl rfl hN hl
    have h_t : σ a * D.t ∈ D.Λ → a * C.t ∈ C.Λ :=
      mul_t_mem_of_conj_isogeny_mul_t_mem σ rfl rfl hN
    rw [map_eq_self_of_mem_quadInt σ ha] at h_per h_t
    exact ⟨h_per, h_t⟩
  obtain ⟨hω, hω_conj⟩ := C.quadGen_mul_t_notMem
  obtain ⟨-, h_gen⟩ := h_end quadGen_mem_quadInt
  obtain ⟨-, h_gen_conj⟩ := h_end (conj_mem_quadInt quadGen_mem_quadInt)
  exact ⟨{ D with
    mul_mem_of_quadInt := fun ha ↦ (h_end ha).1
    quadGen_mul_t_notMem := ⟨mt h_gen hω, mt h_gen_conj hω_conj⟩ }, rfl, rfl⟩

/-- For a CM datum `C` with `d` a prime `≡ 7 (mod 8)` and an automorphism `σ` of `ℂ` over
`K = ℚ(√-d)` there is a CM datum whose number `a₁` is the conjugate `σ C.a₁` of that of `C`.
The proof takes the lattice with the invariants `σ g₂`, `σ g₃`. -/
lemma exists_galConjugate : ∃ C' : CMLattice d, C'.a₁ = σ C.a₁ := by
  obtain ⟨L, hg₂, hg₃⟩ : ∃ L : PeriodPair, L.g₂ = σ C.g₂ ∧ L.g₃ = σ C.g₃ :=
    exists_lattice_of_g₂_g₃
      (by simpa [map_ofNat] using σ.injective.ne (weierstrass_disc_ne_zero C.periodPair))
  obtain ⟨C', -, h_a₁⟩ := C.exists_galConjugate_of_g₂_g₃ σ L hg₂ hg₃
  exact ⟨C', h_a₁⟩

/-- The conjugate curve: a chosen CM lattice whose number `a₁` is `σ C.a₁`, see
`New.CMLattice.galConjugate_a₁`. -/
noncomputable def galConjugate : CMLattice d := (C.exists_galConjugate σ).choose

/-- For `d` a prime `≡ 7 mod 8` and `σ` an automorphism of `ℂ` fixing `QuadField d = ℚ(√-d)`, the
Galois conjugate `C.galConjugate σ` of a CM lattice `C` has number `a₁` equal to `σ C.a₁`. Here `a₁`
is the chosen square root of `12 ℘(t)`, for `t` the 2-torsion point of `C`. -/
lemma galConjugate_a₁ : (C.galConjugate σ).a₁ = σ C.a₁ := (C.exists_galConjugate σ).choose_spec

end CMLattice

/-! ### The theta function of a conjugate datum -/

end New

end ConjugateCurve
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.Doubling
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-!
## The quartic forms of doubling over ℂ_p

If `c` is integral and `c ^ 4 - 64` is a unit, the two forms have no nontrivial common zero over
the residue field of `ℂ_p`.
-/

section DoublingForms

open _root_.IsLocalRing

namespace New

variable {p : ℕ} [Fact p.Prime]

lemma norm_coe_valRingCp_le_one (a : valRingCp p) : ‖(a : ℂ_[p])‖ ≤ 1 :=
  a.property

end New

end DoublingForms
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.IntegralParameter
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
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

@[simp]
lemma constantCoeff_rescale {a : ℂ_[p]} {f : ℂ_[p]⟦X⟧} :
    (rescale a f).constantCoeff = f.constantCoeff := by simp [rescale]

@[simp]
lemma rescale_smul {a c : ℂ_[p]} {f : ℂ_[p]⟦X⟧} : rescale a (c • f) = c • rescale a f := by
  ext n
  simp [mul_left_comm]

/-- The series `f(T)` and `f` have the same constant term, if `T(0) = 0`. -/
@[simp]
lemma constantCoeff_subst_eq {T : ℂ_[p]⟦X⟧} (hT₀ : T.constantCoeff = 0) {f : ℂ_[p]⟦X⟧} :
    constantCoeff (f.subst T) = f.constantCoeff :=
  constantCoeff_subst_of_constantCoeff_eq_zero T hT₀ f

/-- If `T` may be substituted into series, the substitution `f ↦ f(T)` is continuous for the
topology of coefficientwise convergence. -/
@[fun_prop]
lemma continuous_subst {T : ℂ_[p]⟦X⟧} (hT : HasSubst T) :
    Continuous (subst T : ℂ_[p]⟦X⟧ → ℂ_[p]⟦X⟧) := by
  refine continuous_pi fun α ↦ ?_
  -- Only finitely many powers `T ^ n` have a nonzero `α`-th coefficient (apply finiteness to the
  -- series `mk 1` with all coefficients `1`), so the `α`-th coefficient of `subst T f` is a sum
  -- over a finite set that does not depend on `f`.
  have h_fin : (Function.support fun n : ℕ ↦ MvPowerSeries.coeff α (T ^ n)).Finite := by
    simpa [Function.HasFiniteSupport] using coeff_subst_finite hT (mk (R := ℤ) 1) α
  have h_sum (f : ℂ_[p]⟦X⟧) : MvPowerSeries.coeff α (subst T f) =
      ∑ n ∈ h_fin.toFinset, coeff n f • MvPowerSeries.coeff α (T ^ n) := by
    rw [coeff_subst hT, finsum_eq_sum_of_support_subset_of_finite _ (by simp) h_fin]
  exact .congr (by fun_prop [coeff]) fun f ↦ (h_sum f).symm

end New

end IntegralParameter

/-! ## Congruence parts and integral solutions of a functional equation -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.IntegralSections
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

lemma monomialDeg_sub_sub {i e : ℕ} (h_le : 2 * i + 3 * e ≤ m) :
    monomialDeg (m - 2 * i - 3 * e, i, e) = m := by
  grind

/-! ### Units at the points `t / 2 ^ i`

The lemmas of this part prove the case of the theorem on Siegel units (Ramachandra, Robert) that is
used. The proof follows the pair `w(u) = (ιₚ θ[u] ^ 2, ιₚ σ[u] ^ 2)` of elements of `ℂ_p`, that is
`squarePair u`, under doubling. -/

/-! ### Interpolation and the integrality principle -/

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.ChowlaSelberg
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Finset end GRHReadable.Finset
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

omit [PrimeSevenModEight d] in
/-- `u⁻¹ 𝔞⁻¹ M' ⊆ M` if and only if `M' ⊆ u 𝔞 M`, for `𝓞_K`-submodules `M`, `M'` of `ℂ` and a pair
`x = (u, 𝔞)`, with `scaledIdeal d x = u 𝔞`. -/
lemma QuadField.scaledIdeal_inv_mul_le_iff
    (x : ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ)
    {M M' : Submodule (𝓞 (QuadField d)) ℂ} :
    scaledIdeal d x⁻¹ * M' ≤ M ↔ M' ≤ scaledIdeal d x * M :=
  Units.inv_mul_le_iff ((scaledIdeal d).toHomUnits x)

/-- Let `d` be a prime `≡ 7 (mod 8)`. An automorphism `σ` of `ℂ` over `K = ℚ(√-d)` respects
isogenies: if `scaledIdeal d x = u 𝔞`, for `x = (u, 𝔞)`, multiplies the lattice of `C` into that of
`D`, then `σ(u) 𝔞` multiplies the lattice of `C.galConjugate σ` into that of `D.galConjugate σ`.
Here `C.galConjugate σ` is a chosen CM lattice whose number `a₁` is `σ a₁`, where `a₁` is the chosen
square root of `12 ℘(t)` at the point `t` of order two, with the lattice scaled so that
`℘''(t) = 2`. -/
lemma CMLattice.scaledIdeal_map_mul_galConjugate_le (σ : Gal(ℂ/QuadField d)) {C D : CMLattice d}
    {x : ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (h_le : scaledIdeal d x * C.latticeModule ≤ D.latticeModule) :
    scaledIdeal d (x.1.map σ, x.2) * (C.galConjugate σ).latticeModule ≤
      (D.galConjugate σ).latticeModule := by
  simp_rw [Submodule.mul_le, mem_scaledIdeal] at h_le ⊢
  rintro _ ⟨y, hy, rfl⟩ l hl
  obtain ⟨N, hN⟩ := exists_isIsogeny_of_mul_mem_lattice (h_le _ ⟨y, hy, rfl⟩)
  -- `using!` reads the membership in `latticeModule` as one in the lattice
  simpa [show σ (y : ℂ) = y from σ.commutes y] using!
    conj_isogeny_mul_mem_lattice σ (C.galConjugate_a₁ σ) (D.galConjugate_a₁ σ) hN hl

/-- If the lattice of `D` is `u 𝔞` times that of `C`, for `x = (u, 𝔞)`, then for `σ` an automorphism
of `ℂ` over `K` the lattice of `D.galConjugate σ` is `σ(u) 𝔞` times that of `C.galConjugate σ`. -/
lemma CMLattice.latticeModule_galConjugate_eq_mul (σ : Gal(ℂ/QuadField d)) {C D : CMLattice d}
    {x : ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (h_lattice : D.latticeModule = scaledIdeal d x * C.latticeModule) :
    (D.galConjugate σ).latticeModule =
      scaledIdeal d (x.1.map σ, x.2) * (C.galConjugate σ).latticeModule := by
  refine le_antisymm ?_ (scaledIdeal_map_mul_galConjugate_le σ h_lattice.ge)
  have h_inv : scaledIdeal d (x.1.map σ, x.2)⁻¹ * (D.galConjugate σ).latticeModule ≤
      (C.galConjugate σ).latticeModule :=
    (scaledIdeal_map_mul_galConjugate_le σ ((scaledIdeal_inv_mul_le_iff x).2 h_lattice.le) :)
  exact (scaledIdeal_inv_mul_le_iff _).1 h_inv

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.ContinuationAtOne
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The `d`-th power of a Hecke character of type `n` is a Hecke character of type `d • n`. -/
lemma pow (hψ : IsHeckeOfType ψ n) (d : ℕ) : IsHeckeOfType (ψ ^ d) (d • n) := by
  have h_ker_le : ψ.ker ≤ (ψ ^ d).ker := fun y hy ↦ by simp [MonoidHom.mem_ker.mp hy]
  refine ⟨Subgroup.isOpen_mono h_ker_le hψ.isOpen_ker, fun x ↦ ?_⟩
  -- Raise the defining identity of `ψ` to the power `d`.
  simpa [Finset.prod_pow, zpow_mul', ← mul_pow] using
    congrArg (· ^ d) (hψ.apply_principalIdele_mul_prod_eq_one x)

/-- Over a CM field, a Hecke character of nonzero type `n` is nontrivial. -/
lemma ne_one (hψ : IsHeckeOfType ψ n) [IsCMField K] (hn : n ≠ 0) : ψ ≠ 1 := by
  -- If `ψ = 1`, the function `F y = ∏ (y u / ‖y u‖) ^ n u` on `∏ ℂ` is `1` on the dense set of
  -- nonzero elements of `K`, so also at a point `y₀` of continuity; but we can arrange `F y₀ = -1`.
  rintro rfl
  obtain ⟨w, hw⟩ : ∃ w : InfinitePlace K, n w ≠ 0 := Function.ne_iff.mp hn
  let F (y : InfinitePlace K → ℂ) : ℂ := ∏ u, (y u / ‖y u‖ : ℂ) ^ n u
  -- The point `y₀` has component `exp (π i / n w)` at `w` and `1` elsewhere.
  let y₀ : InfinitePlace K → ℂ := exp ∘ Pi.single w (log (-1) / n w)
  have h_cont : ContinuousAt F y₀ := by fun_prop (disch := simp [y₀])
  have h_one : ∀ y ∈ Set.range (RingHom.pi Φ : K →+* InfinitePlace K → ℂ) \ {0}, F y = 1 := by
    rintro _ ⟨⟨x, rfl⟩, hx_ne⟩
    have hx : x ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mp hx_ne
    simpa [F] using hψ.apply_principalIdele_mul_prod_eq_one (.mk0 x hx)
  have h_val_one : F y₀ = 1 :=
    h_cont.continuousWithinAt.eq_const_of_mem_closure (denseRange_Φ.sdiff_singleton 0 _) h_one
  have h_val_neg : F y₀ = -1 := calc
    F y₀ = (y₀ w / ‖y₀ w‖ : ℂ) ^ n w := Fintype.prod_eq_single w fun u hu ↦ by simp [y₀, hu]
    -- The factor at `w` is `exp (π i / n w) ^ n w = exp (π i) = -1`.
    _ = -1 := by simp [y₀, log, norm_exp, ← exp_int_mul, mul_div_cancel₀, hw]
  norm_num [h_val_one] at h_val_neg

open _root_.NumberField.mixedEmbedding (mixedSpace)

end IsHeckeOfType

end New

end HeckeContinuation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.PeriodCoefficients
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tilts and period coefficients of p-adic tests: products, comparisons, theories

This file treats the `p`-adic side of the comparison of cohomologies. A `p`-adic test `c`
(`New.Variety.PadicTest`) has a ring `R = c.ProdRing`, a generic ring `R[1/p] = c.GenericRing` and a
tilt `R♭` (`New.Variety.PadicTest.tilt`), an algebra over `O♭ = OFlat`. Here `^` denotes `p`-adic
completion. `S` is an `A_inf`-algebra and `K` is an `S`-algebra.

## Main definitions and results

* `New.Variety.bijective_prod_tilt`: bijectivity of `x ↦ (f x, g x)`, which recognises a product,
  passes from the rings of `p`-adic tests to their tilts.
* `New.Variety.IsPeriodRingPair`: `S` is `p`-torsion-free and `p`-complete, `p` divides the image of
  `ξ`, and `τ` is a unit in `K`.
* `New.Variety.hasPartitions_periodAlg`: a functor `Ψ` with an isomorphism `θ` from the period
  coefficients `asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K` turns a product of two tests into a
  product (`New.Variety.HasPartitions`).
* `New.Variety.CoeffCompBijective.periodAlg_of_almostCoeff`: for an `A_inf`-algebra `S` with
  `IsPeriodRingPair p S K` and `Flat S K`, under base-change hypotheses on `N` and `N'` and with
  `ψ`, `ψ'` perfect and torsion-free, bijectivity of a comparison of cohomology groups
  (`New.Variety.CoeffCompBijective`) passes from the coefficients `b ↦ b ⊗ (O♭ ⊗ S) ⊗ 𝔪`
  (`New.Variety.almostCoeff`) to the coefficients `b ↦ K ⊗ (S ⊗ W(b))^` (`New.Variety.periodAlg`).
  The bridge is the ideal `W(𝔪)` of `A_inf` (`New.Lift.wittOfMaxIdeal`). It reduces to `𝔪` modulo
  `p` and contains `τ` (`New.Period.tau`).
* `New.Variety.primitiveMap`: the `O♭`-algebra map `O♭ ⊗_{𝔽_p} LC(Spec R[1/p]) → R♭` that extends
  `New.Variety.locConstToTilt`, where `LC` denotes locally constant functions.
* `New.Variety.tiltTheory`: with coefficients `R ↦ R♭ ⊗_{O♭} M`, a theory (`New.Variety.Theory`)
  along `New.Variety.genericTestOver`.

Notions from other files:
* `New.Period.OFlat`: the ring `O♭`, the inverse limit of `O_C / p` along `x ↦ x ^ p`.
* `New.Variety.IsPerfectTorsionFree b`: the `O♭`-algebra `b` is perfect, and `pFlat`, the class of
  `ξ` modulo `p`, is a non-zero-divisor on it.
* `New.Variety.CoeffCompBijective β α F`: the comparison of cohomology groups along `β` and `α` is
  bijective in every degree for the coefficients `F`.
* `New.Variety.moduleCoeff F`: a functor `F` to modules, read as a functor to abelian groups, to
  serve as coefficients of cohomology.

## Relation to the literature

Known; see `Lib.PadicComparison.Descent.TestCovers` and `Lib.PadicComparison.HodgeTate.PeriodMap`
for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Products of p-adic tests under tilting and product-preserving functors

A product of two objects is recognised here by the map `x ↦ (f x, g x)` being bijective.
-/

/-!
## Period ring pairs and additivity of period coefficients

Let `S` be an `A_inf`-algebra and `K` an `S`-algebra. The period coefficient sends a `p`-adic test
with ring `R` to `K ⊗ (S ⊗ W(R♭))^`, where `^` is `p`-adic completion. `Ψ` is any functor
isomorphic to it.
-/

section PeriodPairs

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Algebra _root_.CategoryTheory.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.PadicTest _root_.Equiv

variable (p : ℕ) (S : Type) [CommRing S]
  (K : Type _) [CommRing K] [Algebra S K] [ThePrime p] [Algebra Ainf S]
  {Ψ : PadicTest ⥤ ModuleCat K}

/-- The `A_inf`-algebra `S` is `p`-torsion-free and `p`-adically complete, `p` divides the image of
`ξ` in `S`, and the image of `τ` in the `S`-algebra `K` is a unit. -/
structure IsPeriodRingPair extends isCompleteTorsionFree : IsCompleteTorsionFree S where
  /-- The prime `p` divides the image of `ξ` in `S`. -/
  dvd_xi : (p : S) ∣ algebraMap Ainf S xi
  /-- The image of `τ` in `K` is a unit. -/
  isUnit_tau : IsUnit (algebraMap S K (algebraMap Ainf S tau))

end PeriodPairs

/-! ## Passing bijectivity from almost coefficients to period coefficients -/

/-!
## Near-zero submodules and the generic fibre of a p-adic test

* `New.Variety.PadicTest.nearZeros`: the submodule of near-zero elements.
* `New.Variety.PadicTest.bijective_locConstAlg_map_algebraMap`: locally constant functions on
  `Spec R` and on `Spec R[1/p]` correspond.
* `New.Variety.genericTestOver`: the functor `c ↦ R[1/p]` to tests over `Ω`.
-/

/-!
## Locally constant functions into the tilt and the theory R♭ ⊗ M

Take an ideal `I` of `R[1/p]`. The maps of tests that kill `I` are those whose tilt factors through
the perfect quotient of `R♭` by the ideal `New.Variety.PadicTest.tiltNearZeros`.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.PerfectLine
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The perfect projective line glued from two perfect discs has the cohomology of a point

The perfect projective line on p-adic tests S is a model on which classes on ℙ¹ are computed. Its
two discs are represented in the tilt S^♭ by O^♭[ℚ≥0], and its torus by O^♭[ℚ].

* `New.Variety.PerfectLine.gluing`: the gluing map ℤ[torus ⊔ point] → ℤ[two discs]; it is injective
  (a monomorphism). Its cokernel plays the role of the perfect line with the point ∞ killed.
* `New.Variety.PerfectLine.oneSub_comp_gluing`: the operators 1 − (T^s ↦ χ(s) T^s) commute with the
  gluing map.
* `New.Variety.PerfectLine.isCohomEquiv_gluing_tilt`,
  `New.Variety.PerfectLine.isCohomEquiv_gluing_generic`: over each test c the gluing map induces
  bijections on cohomology. This holds for coefficients G(S^♭), where G is built from an O^♭-module
  N and is assumed acyclic on perfect rings. It also holds for S[1/p].
* `New.Variety.PerfectLine.subsingleton_H_cokernel_gluing`: then M ⊗ cokernel has no cohomology, for
  every M with flat values.

Idea: all cohomology is in degree 0, where the map is the splitting of a Laurent polynomial into two
parts according to the sign of the exponent. `New.Period.OFlat` is O^♭, the tilt of the ring of
integers O_C of ℂ_p.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product.
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A). ℤ[Y] has flat base change (`HasFlatBaseChange`) when tensoring by a
  flat module M commutes with its cohomology with module coefficients.

## Relation to the literature

Known; see `Lib.Cohomology.ProjectiveLine.ConstantLineFormula` for sources.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.AddMonoidAlgebra _root_.GRHReadable.New.Period _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.New.Variety.PadicTest _root_.NNRat
open _root_.CommAlgCat hiding of

namespace PerfectLine

variable {p : ℕ} [ThePrime p]
  (χ : Multiplicative ℚ →* OFlat) {S : Type} [AddCommMonoid S]
  (f : S →+ ℚ) (g : ℚ≥0 →+ ℚ) {b b' : CommAlg OFlat} (a : ULift.{1} Bool)
  (X : PadicTest ⥤ Type 1 := onePointFunctor PadicTest)

/-! ### The discs, the torus and the gluing map -/

/-- For an additive commutative monoid S, the monoid algebra O^♭[S], as a commutative
O^♭-algebra. -/
abbrev monoidAlg (S : Type) [AddCommMonoid S] : CommAlgCat OFlat := CommAlgCat.of OFlat OFlat[S]

/-- For a character χ of ℚ with values in O^♭ and an additive map f: S → ℚ, the O^♭-algebra
endomorphism T^s ↦ χ(f(s)) T^s of O^♭[S]. -/
def charTwist : monoidAlg S ⟶ monoidAlg S :=
  ofHom (lift OFlat OFlat[S] S
    ((algebraMap OFlat OFlat[S]).toMonoidHom.comp (χ.comp f.toMultiplicative) * of OFlat S))

/-- For an additive map g: ℚ≥0 → ℚ, the map of monoid algebras O^♭[ℚ≥0] → O^♭[ℚ] over O^♭
sending T^a to T^{g(a)}. -/
abbrev discToTorus : monoidAlg ℚ≥0 ⟶ monoidAlg ℚ := ofHom (mapDomainAlgHom OFlat OFlat g)

/-- Evaluation at T = 0: the O^♭-algebra map from O^♭[ℚ_{≥0}] to b sending T^0 to 1 and T^a to 0
for a > 0. -/
abbrev evalZero (b : CommAlgCat OFlat) : monoidAlg ℚ≥0 ⟶ b :=
  ofHom (lift OFlat b ℚ≥0 ⟨⟨fun s ↦ if s = 1 then 1 else 0, ite_eq_left rfl⟩, by aesop⟩)

variable (B : ULift.{1} Bool → CommAlg OFlat)
  (ψ : CommAlg OFlat ⥤ CommAlg OFlat := 𝟭 (CommAlg OFlat))

@[simp]
lemma evalZero_comp (g : b ⟶ b') : evalZero b ≫ g = evalZero b' := by aesop

variable {B : ULift.{1} Bool → CommAlg OFlat} (Δ : ∀ b : ULift.{1, 0} Bool, B b ⟶ B b)
  {N : ModuleCat OFlat}

/-! ### Origins, the operator 1 − Δ, and injectivity of the gluing map -/

@[simp]
lemma charTwist_comp_evalZero : charTwist χ g ≫ evalZero b = evalZero b := by
  ext
  simp_all [charTwist]

/-- For an additive map `g : ℚ≥0 → ℚ`, twisting `O^♭[ℚ≥0]` by `χ ∘ g` and then sending `T^a` to
`T^{g(a)}` is the same as first sending `T^a` to `T^{g(a)}` and then twisting `O^♭[ℚ]` by `χ`. -/
@[reassoc]
lemma charTwist_comp_discToTorus :
    charTwist χ g ≫ discToTorus g = discToTorus g ≫ charTwist χ (AddMonoidHom.id ℚ) := by
  ext
  simp [charTwist]

open _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.LinearEquiv _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison

end PerfectLine

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable {j : ℕ} {𝔰 : Shape}

namespace RealPlace

/-- The matrix 1 − CCᴴ + ChCᴴ; for orthonormal columns C it acts by h on their span and fixes
the orthogonal complement. -/
def actOnCols {m : Type*} [Fintype m] (C : Matrix 𝔰.BesselIndex m ℂ) (h : Matrix m m ℂ) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
  1 - C * Cᴴ + C * h * Cᴴ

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

/-- `embedH h` acts as `h` on the span of the `x_i` and as the identity on its orthogonal
complement. -/
theorem coe_embedH (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    (embedH h).val.val = actOnCols 𝔰.definiteCols h.val.val := by
  simp [actOnCols, val_toBesselH_apply_coe, inclMatrix, ← ext_iff, Matrix.one_apply, mul_apply]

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
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The embedding `New.RealPlace.embedH` of U(κ) in G₁ is continuous. -/
@[fun_prop]
lemma continuous_embedH : Continuous (embedH (𝔰 := 𝔰)) := by
  simp only [continuous_U_iff_matrix, coe_embedH, actOnCols]
  fun_prop

/-! ### The dilation and conjugation invariance -/

/-! ### Lebesgue measure in the free entries is a two-sided Haar measure -/

/-- `New.RealPlace.unipotentOf`, the parametrisation of 𝖴⁰, is continuous. -/
@[fun_prop]
lemma continuous_unipotentOf : Continuous (unipotentOf (𝔰 := 𝔰)) := by
  simp only [continuous_U_iff_matrix, unipotentOf]
  fun_prop

/-- `New.RealPlace.liftUnitriangular`, the lift to G₁ (into 𝖴) of the unitriangular (ϱ + 1)×(ϱ + 1)
matrices: its block on the frame e_0, …, e_{ϱ-1}, z has the entries `x : UpperEntries 𝔰.n` above
the diagonal. It is continuous. -/
@[fun_prop]
theorem continuous_liftUnitriangular : Continuous (liftUnitriangular (𝔰 := 𝔰)) := by
  simp only [continuous_U_iff_matrix, liftUnitriangular]
  fun_prop

/-!
### Balls in 𝖴⁰ and tubes along 𝖴⁰

Write e, x, e* for the rows of basis vectors (e_a), (x_i), (e*_a); there are ϱ = n − 1 vectors e_a
and k = |κ| vectors x_i. An element of 𝖴⁰ acts like an Eichler map with matrix entries: it is given
by a k×ϱ matrix ω and a ϱ×ϱ matrix μ with μ + μᴴ = ωᴴ ω. The inverse of (ω, μ) is (−ω, μᴴ), so the
balls are symmetric.
-/

/-- Minus the block of u in the rows x_i and the columns e*_a. For u in 𝖴⁰ this is the matrix ω in
u e* = e* − x ω − e μ; its columns are vectors of the span X₀ of the x_i. -/
def eichlerVectors (u : 𝔰.G₁) : Matrix 𝔰.κ (Fin 𝔰.ϱ) ℂ :=
  -(𝔰.definiteColsᴴ * u.val.val * 𝔰.dualCols)

/-- Minus the block of u in the rows e_a and the columns e*_b. For u in 𝖴⁰ this is the matrix μ in
u e* = e* − x ω − e μ. -/
def eichlerScalars (u : 𝔰.G₁) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ :=
  -(𝔰.isotropicColsᴴ * u.val.val * 𝔰.dualCols)

@[fun_prop]
lemma continuous_eichlerVectors : Continuous (eichlerVectors (𝔰 := 𝔰)) := by
  fun_prop [eichlerVectors]

@[fun_prop]
lemma continuous_eichlerScalars : Continuous (eichlerScalars (𝔰 := 𝔰)) := by
  fun_prop [eichlerScalars]

end New.RealPlace

end UnipotentMeasure

/-! ## σ-finiteness of Haar measures on G₁ -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.ComplexPlace
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The place ℂ: polar coordinates, Cartan decomposition and the measure of the hyperboloid

The archimedean instance of the local theory: the place `ℂ` and the top floor `ϱ` of the group
`New.Shape.G₁`, the unitary group of `ϱ` hyperbolic planes plus `V_ϱ = X₀ ⊕ ℂ z`, where `X₀ = ℂ^κ`
is standard and `h(z, z) = -1`. `New.RealPlace.embedH` embeds `U(X₀)` (written `U 1`) in it.
`floorGroup l` is the subgroup that fixes the basis vectors of the floors below `l`.

* `New.Floors.complexPlace`, `New.Floors.complexBasis`: `ℂ` is a place (`New.Floors.Place`); a
  hyperbolic basis of `V_ϱ`.
* `New.Floors.lintegral_eq_polar`: polar coordinates on `ℂ^κ` by the unitary group.
* `New.Floors.cellChart`, `New.Floors.cellDensity`, `New.Floors.cellLaw`: for each floor a chart
  `ℂ → G₁` (a boost at the top for `c ≠ 0`, a Weyl element otherwise), its density, and the law of
  its inverse.
* `New.Floors.cartan_decomposition`: the Cartan decomposition `U(X₀) · boost · U(X₀)` of an element
  of the top floor group whose corner entry `h(z, σ z)` has absolute value above 1.
* `New.Floors.map_orbitPoint_cellLaw_top`: polar coordinates for the measure of the hyperboloid
  `h(v, v) = -1`.

Notions from other files:
* `New.Shape.middleGram`: for a scalar N, the diagonal matrix on κ plus one point, with entries 1 on
  κ and −N at the extra point.
* `New.Floors.FloorGroups.orbitPoint`: for b ≤ ϱ and an isometry g, the vector g⁻¹f_b, where
  f = (e_0, …, e_{ϱ-1}, z) is the frame; `𝔰.top` is the position ϱ of z.
* `New.Floors.HyperbolicBasis.floorQuadricMeasure`: the measure on a quadric in V_b, a level set of
  v ↦ h(v, v) (by default h(f_b, f_b)): the image of `New.Floors.Place.quadricMeasure` under the
  basis `F.floorBasis b`.
* `New.realFrameGram`: for y in G₁, the (ϱ+1)×(ϱ+1) complex matrix Z(y) of products h(f_j, y f_l) of
  the frame with its translate.

## Relation to the literature

Known results: polar coordinates on ℂ^κ, the Cartan decomposition of a unitary group of rank one,
and the invariant measure of the hyperboloid h(v, v) = −1, here written in the coordinates of the
top floor. Source: Knapp, Lie Groups Beyond an Introduction; Helgason, Groups and Geometric
Analysis, Ch. I §5.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.New.RealPlace _root_.Sum _root_.Set.Sum _root_.GRHReadable.New.Floors.FloorGroups _root_.GaussianFourier _root_.ComplexOrder _root_.GRHReadable.Function _root_.Function

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure under `r ↦ r i`,
modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant `c = π ^ 2`. -/
@[simps]
instance complexPlace : Place ℂ := by
  -- The kernel is the Gaussian `exp (-‖x‖²)`, and `gauss` says that its integral is `π`.
  have gauss := HasGaussianIntegral.integral_exp_eq (V := ℂ) one_pos
  have integrable := Integrable.of_integral_ne_zero (gauss.trans_ne (by simp))
  -- its Fourier transform, and the mass of `π exp (-‖x‖²)` as a Lebesgue integral
  have fourier (z : ℂ) := integral_cexp_neg_mul_sq_norm_add (b := 1) one_pos (2 * I) (z / I)
  have mass := ofReal_integral_norm_eq_lintegral_enorm (integrable.const_mul π)
  refine .mk (toTraceOne := ⟨2⁻¹, by norm_num⟩) (skewUnit := .mk0 (I / 2) (by norm_num))
    (skewMeasure := volume.map fun r : ℝ ↦ ⟨r * I, by simp [skewAdjoint.mem_iff]⟩)
    (modulus := ⟨⟨(‖·‖ₑ ^ 2), by norm_num⟩, by norm_num [mul_pow]⟩)
    (ψ := ⟨wave, by norm_num [wave], by simp [← Complex.exp_add, sub_add_sub_comm, wave]⟩)
    (kernelBound := .ofReal (π ^ 2))
    (haar := ?haar) (continuous_psi := show Continuous wave by fun_prop [wave])
    (measurable_modulus := show Measurable fun x : ℂ ↦ ‖x‖ₑ ^ 2 by fun_prop)
    (star_skewUnit := by norm_num [neg_div]) (measurePreserving_split := ⟨by fun_prop, ?split⟩)
    (modulus_star_and_neg := by norm_num)
    (map_mulVec_volume := by norm_num +contextual
                               [Fock.map_mulVec_addHaar_eq_smul, ENNReal.inv_pow])
    (ae_isUnit := by simpa using ae_ne volume 0)
    (exists_locallyIntegrable_bound := ⟨(‖·‖⁻¹), ?int, by norm_num [ENNReal.inv_pow]⟩)
    (norm_psi := by norm_num)
    (exists_plancherel_kernel :=
      ⟨_, by fun_prop, integrable, fun _ ↦ (exp_pos _).le, by norm_num, ?ker⟩)
  case haar =>
    -- `r ↦ r * I` is a bicontinuous additive isomorphism onto the skew elements
    refine AddEquiv.isAddHaarMeasure_map _ ⟨⟨_, (·.1.im), by
      norm_num [LeftInverse], ?_⟩, by norm_num [add_mul]⟩
      ?_ ?_
    · simp_all [RightInverse, Complex.ext_iff, self_eq_neg, LeftInverse, skewAdjoint.mem_iff]
    all_goals
      norm_num
      fun_prop
  case split =>
    -- with `τ = 1 / 2` and `δ = I / 2` the splitting sends `(r I, s I)` to `r + s I`
    rw [map_prod_map, Measure.map_map, ← volume_preserving_equiv_real_prod.symm.2] <;> try fun_prop
    congr 1
    simp [Complex.ext_iff, funext_iff]
  -- the bound `‖x‖⁻¹` is locally integrable, ℂ having real dimension 2
  case int =>
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_ ?_ (by fun_prop) <;>
      norm_num [rpow_neg_one]
  case ker =>
    -- by `fourier` the inner integral is `π exp (-‖z‖²)`, whose integral is `π ^ 2`
    simp_all [← Complex.exp_add, ↓sub_conj, mul_right_comm _ _ I, ← sub_eq_add_neg, sq,
      ← ofReal_norm, abs_of_pos pi_pos, neg_add_eq_sub, integral_const_mul, wave, norm_exp]
    grind

/-- The boost in the plane of k₀ and z with parameter a, for 1 ≤ |a|. With s = √(|a|² - 1) it acts
on that plane by the matrix with rows (conj a, s) and (-s, -a), and it fixes the other basis
vectors. -/
def cellBoost (𝔰 : Shape) (a : ℂ) (ha : 1 ≤ ‖a‖) : 𝔰.G₁ :=
  let s : 𝔰.κ → ℂ := √(‖a‖ ^ 2 - 1) • Pi.single 𝔰.k₀ 1
  let boost : Matrix (𝔰.κ ⊕ Unit) (𝔰.κ ⊕ Unit) ℂ :=
    fromBlocks (diagonal (update 1 𝔰.k₀ (conj a))) (replicateCol Unit s) (-replicateRow Unit s)
      (of fun _ _ ↦ -a)
  U.of IsHermitianUnit.isUnit (fromBlocks 1 0 0 (fromBlocks boost 0 0 1)) <| by
    simp [boost, s, splitGram, middleGram, ← ext_iff, diagonal_apply, update_apply, apply_ite conj,
      ← ofReal_mul, RCLike.star_def, ha, fromBlocks_conjTranspose, fromBlocks_multiply,
      Matrix.one_apply, Matrix.mul_apply, Pi.single_apply, conj_mul']
    grind [conj_mul']

/-- The boost depends continuously on its parameter. -/
@[fun_prop]
lemma continuous_cellBoost (𝔰 : Shape) {X : Type*} [TopologicalSpace X] {a : X → ℂ}
    (ha : Continuous a) (ha_norm : ∀ x : X, 1 ≤ ‖a x‖) :
    Continuous fun x : X ↦ cellBoost 𝔰 (a x) (ha_norm x) := by
  refine continuous_U_iff_matrix.2 ?_
  simp only [cellBoost, U.of]
  fun_prop

/-- For a ≠ 0 the point a / min(1, |a|) lies outside the open unit disc. -/
lemma one_le_norm_div_min {a : ℂ} (ha : a ≠ 0) : 1 ≤ ‖a / (min 1 ‖a‖ : ℝ)‖ := by
  have h_pos : 0 < min 1 ‖a‖ := lt_min one_pos (norm_pos_iff.2 ha)
  simp [abs_of_pos h_pos, one_le_div h_pos]

/-- The chart of the big cell of floor l. On the top floor and for c ≠ 0 it is the boost at
c / min(1, |c|), which is c if 1 ≤ |c| and c / |c| otherwise. In all other cases it is
`floorWeyl l c`. -/
def cellChart (𝔰 : Shape) (l : ℕ) (c : ℂ) : 𝔰.G₁ :=
  if h : l = 𝔰.ϱ ∧ c ≠ 0 then cellBoost 𝔰 (c / (min 1 ‖c‖ : ℝ)) (one_le_norm_div_min h.2)
  else floorWeyl l c

/-- The density of floor l at c: |c|^{2(k−1)+4(ϱ−l)} for l < ϱ; otherwise
2π^k((|c|²−1)⁺)^{k−1}/(k−1)!; k = |κ|. For l ≥ ϱ and |c| ≤ 1 this is 0 if and only if k > 1. -/
def cellDensity (𝔰 : Shape) (l : ℕ) (c : ℂ) : ENNReal :=
  if l < 𝔰.ϱ then
    ‖c‖ₑ ^ (2 * (𝔰.k - 1) + 4 * (𝔰.ϱ - l))
  else
    ENNReal.ofReal (sphereDensity 𝔰.k (‖c‖ ^ 2 - 1)⁺)

variable {𝔰 : Shape}

/-- The chart of floor l is a measurable function of its parameter. -/
@[fun_prop]
lemma measurable_cellChart {l : ℕ} : Measurable (cellChart 𝔰 l) := by
  refine measurable_unitary_of_coe ?_
  simp -iota [cellChart, cellBoost, apply_dite]
  apply Measurable.ite <;> measurability

/-- The density of floor l is a measurable function on ℂ. -/
@[fun_prop]
lemma measurable_cellDensity {l : ℕ} : Measurable (cellDensity 𝔰 l) := by
  delta cellDensity
  measurability

/-! ### The top floor: Cartan decomposition and the hyperboloid -/

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.CuspKernel
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kernels kill bounded radical-invariant functions; dilations along isotropic subspaces

The file proves that, under hypotheses stated below, integration against an idempotent kernel kills
bounded continuous functions that are left invariant under a radical, namely the elements `r` with
`(r, 1) ∈ D` for a subgroup `D` of `G × ℂˣ`
(`New.DiscreteSeries.integral_idempotentKernel_mul_eq_zero`). It also proves that, for unitary
groups, dilations along an isotropic subspace meet every conjugate of a neighbourhood of `1`
(`New.DiscreteSeries.exists_conj_mem_dilationGroup`). The second result is used for the hypothesis
`hD_near` of the first.

The imported notions used in the statements are:
* `IsIdempotentKernel e`: `e` is continuous, integrable and self-adjoint, `e 1 ≠ 0`, and the
  convolution `e * δ_x * e` is `(e x⁻¹ / e 1) • e`;
* `U J`: the group of invertible matrices `g` with `gᴴ * J * g = J`;
* `dilationGroup A`: the pairs `(g, c)` with `g ∈ U J` and `c` a unit, such that `g * A = c • A`
  and `wᴴ * J * g * v = wᴴ * J * v` whenever the columns of `v` and `w` are `J`-orthogonal to
  those of `A`.

## Relation to the literature

Known result: coefficients of integrable discrete series are cusp forms. The vanishing of constant
terms is proved for any continuous self-adjoint integrable minimal idempotent `e` with `‖e‖ * ℓ`
integrable, tested on bounded continuous functions invariant under the radical, under the
hypotheses on `H`, `ℓ` and `D` stated below. Source: R. Godement, C. R. Acad. Sci. Paris 225
(1947) 521-523, 657-659; N. Wallach, Real Reductive Groups I (1988), ch. 7; the closest to the proof
here are B. Barnes, Proc. Edinburgh Math. Soc. 23 (1980), and A. Valette, Math. Ann. 294 (1992)
277-287.
-/

/-!
## A kernel kills bounded functions left invariant under a radical

`New.DiscreteSeries.integral_idempotentKernel_mul_eq_zero` is the abstract form of the vanishing of
constant terms that makes forms cuspidal. In the application `D` consists of dilations along an
isotropic subspace paired with their scale factors, and `H` is a logarithmic height.
-/

/-! ## Dilations along an isotropic subspace meeting conjugates of balls about 1 -/

section Dilations

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.New _root_.GRHReadable.New.U _root_.Matrix.Norms.L2Operator

/-- Every complex matrix `B` has the same kernel as some orthogonal projection, namely the
projection onto the orthogonal complement of the kernel of `B`. -/
lemma New.DiscreteSeries.exists_isStarProjection_mul_eq_zero_iff {n m : Type} [Fintype n]
    (B : Matrix m n ℂ) :
    ∃ p : Matrix n n ℂ, IsStarProjection p ∧
      ∀ {l : Type} (v : Matrix n l ℂ), p * v = 0 ↔ B * v = 0 := by
  classical
  let p : Matrix n n ℂ := (toEuclideanCLM (𝕜 := ℂ)).symm B.toEuclideanLin.kerᗮ.starProjection
  have h_vec (u : n → ℂ) : p *ᵥ u = 0 ↔ B *ᵥ u = 0 := by
    -- `starProjection_orthogonal_val` would rewrite the projection to a difference first.
    simp [← p.ofLp_toEuclideanCLM (.toLp 2 u), p, -starProjection_orthogonal_val,
      starProjection_apply_eq_zero_iff]
  refine ⟨p, .map isStarProjection_starProjection (toEuclideanCLM (𝕜 := ℂ)).symm, fun v ↦ ?_⟩
  simp_rw [Matrix.ext_col_iff]
  -- The columns of `p * v` are the images under `p` of the columns of `v`.
  exact forall_congr' fun j ↦ h_vec (v.col j)

/-- Dilations near `1`. Let `J` be a hermitian involution, let the columns of `A` be isotropic for
`J`, and let `c > 0` and `x ∈ U J`, the group of `g` with `gᴴ * J * g = J`. Then some `y ∈ U J` is
within distance `c` of `1` for the operator norm, and `x * y * x⁻¹` is a dilation along `A` by the
factor `1 + c`: this element `g` has `g * A = (1 + c) • A`, and `wᴴ * J * g * v = wᴴ * J * v`
whenever `Aᴴ * J * v = 0` and `Aᴴ * J * w = 0`. -/
theorem New.DiscreteSeries.exists_conj_mem_dilationGroup {n m : Type} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℂ} {A : Matrix n m ℂ} [hJ : IsHermitianInvolution J] (hA : Aᴴ * (J * A) = 0)
    (x : U J) {c : ℝ} (hc : 0 < c) :
    ∃ y : U J,
      dist (y : Matrix n n ℂ) 1 ≤ c ∧
      (x * y * x⁻¹, Units.mk0 (1 + c : ℂ) (mod_cast (add_pos one_pos hc).ne')) ∈
        dilationGroup A := by
  -- Let `p` be the orthogonal projection onto the span of the columns of `x⁻¹ * A`, the
  -- orthogonal complement of the kernel of `B = (x⁻¹ * A)ᴴ`, and `q = J * p * J`.
  -- The dilation is `y = 1 + c • p - (c / (1 + c)) • q`.
  let X : Matrix n n ℂ := x
  let B : Matrix m n ℂ := Aᴴ * (J * X * J)
  obtain ⟨p, hp, h_ker⟩ := exists_isStarProjection_mul_eq_zero_iff B
  let q : Matrix n n ℂ := J * p * J
  have hp_herm : pᴴ = p := hp.isSelfAdjoint
  have hJ_herm : Jᴴ = J := hJ.isHermitian
  have hJ_cancel {l : Type} (v : Matrix n l ℂ) : J * (J * v) = v := by
    simp [← J.mul_assoc, hJ.mul_self]
  have hX_adjoint : Xᴴ * J = J * X⁻¹ := by simpa using (form_mul_inv_eq x).symm
  -- `p` fixes the columns of `Bᴴ = x⁻¹ * A`.
  have h_fix : p * (X⁻¹ * A) = X⁻¹ * A := by
    have hB_adjoint : (B * (p - 1))ᴴ = 0 := by
      simp [(h_ker (p - 1)).1 (by simp [mul_sub, hp.isIdempotentElem.eq])]
    -- `↓` distributes the adjoint before the product inside it is rewritten.
    simpa [B, hJ_herm, hp_herm, Matrix.mul_assoc, hX_adjoint, hJ_cancel, Matrix.sub_mul,
      sub_eq_zero, ↓conjTranspose_mul] using hB_adjoint
  -- `p * J * x⁻¹` kills whatever is `J`-orthogonal to `A`, and likewise after taking adjoints.
  have h_kill {l : Type} (v : Matrix n l ℂ) (hv : Aᴴ * (J * v) = 0) : p * (J * (X⁻¹ * v)) = 0 := by
    simpa [h_ker, B, X, Matrix.mul_assoc, hJ_cancel] using hv
  have h_kill_adjoint {l : Type} (w : Matrix n l ℂ) (hw : Aᴴ * (J * w) = 0) (z : Matrix n n ℂ) :
      wᴴ * (J * (X * (p * z))) = 0 := by
    have hpw_adjoint : (p * (Xᴴ * J * w))ᴴ * z = 0 := by simp [hX_adjoint, J.mul_assoc, h_kill w hw]
    simpa [hJ_herm, hp_herm, Matrix.mul_assoc] using hpw_adjoint
  -- As `A` is isotropic, so is the range of `p`.
  have h_isotropic_mul (z : Matrix n n ℂ) : p * (J * (p * z)) = 0 := by
    simpa [h_ker, B, Matrix.mul_assoc, hJ_cancel] using h_kill_adjoint A hA z
  have h_isotropic : p * (J * p) = 0 := by simpa using h_isotropic_mul 1
  -- `y` preserves `J`: expand, using `p * p = p`, `J * J = 1` and `p * J * p = 0`.
  let y : Matrix n n ℂ := 1 + c • (p - (1 + c)⁻¹ • q)
  have h_expand : yᴴ * J * y =
      J + (c - c * (1 + c)⁻¹ - c * (c * (1 + c)⁻¹)) • (p * J + J * p) := by
    simp [y, q, hJ_herm, hp_herm, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, hJ_cancel,
      h_isotropic, h_isotropic_mul, hJ.mul_self, hp.isIdempotentElem.eq,
      hp.isIdempotentElem.mul_self_mul, star]
    module
  have hy : yᴴ * J * y = J := by
    simp [h_expand, show c - c * (1 + c)⁻¹ - c * (c * (1 + c)⁻¹) = 0 by field]
  refine ⟨of hJ.isUnit y hy, ?_, ?_, fun v w hv hw ↦ ?_⟩
  · -- `p` and `q` are orthogonal projections with `p * q = 0`, so `‖p - s • q‖ ≤ 1` for `|s| ≤ 1`.
    have hq : IsStarProjection q := by
      simp [q, isStarProjection_iff', star, hJ_herm, mul_assoc, hJ_cancel, hp_herm,
        hp.isIdempotentElem.mul_self_mul]
    have h_norm : ‖p - (1 + c)⁻¹ • q‖ ≤ 1 := by
      grw [hp.isSelfAdjoint.norm_sub_eq_max, norm_smul, hq.norm_le, hp.norm_le]
      · simp [abs_of_pos, inv_le_one₀, add_pos, hc, hc.le]
      · exact (IsSelfAdjoint.all (1 + c)⁻¹).smul hq.isSelfAdjoint
      · simp [q, mul_assoc, h_isotropic_mul]
    simpa [y, norm_smul, hc, abs_of_pos] using h_norm
  · -- On `x⁻¹ * A` the projection `p` is the identity and `q` vanishes.
    simp [y, q, X, Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, h_fix,
      h_kill A hA, add_smul]
  · -- Between vectors `J`-orthogonal to `A` the terms with `p` and with `q` both vanish.
    suffices wᴴ * (J * (X * y * X⁻¹ * v)) = wᴴ * (J * v) by simpa [X] using this
    simp [y, q, X, mul_assoc, add_mul, sub_mul, mul_add, mul_sub, h_kill v hv, h_kill_adjoint w hw]

end Dilations
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.LatticeCovolumes
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lattice indices, primitive matrices, Jacobi's identity and covolumes of fundamental domains

The first part is lattice algebra over an adelic pair `R ⊆ A` (`New.IsAdelic`; among its conditions,
`R` is open and compact in `A`), modelled on `New.Ô` inside the finite adeles. The file proves
results on indices and determinants under integral base change. For a CM field `E`, it then gives
tools for computing, coordinate by coordinate, the covolume of an arithmetic subgroup of a unipotent
group.

## Main definitions and results

* `New.genIndex_det_conj_of_isIntMatrix`: the size of a determinant does not change under an
  integral base change with integral inverse.
* `New.exists_isPrimitiveMatrix_mul_fromBlocks`, `New.exists_preimageLattice_eq_colLattice`: a left
  invertible matrix becomes primitive after multiplication by an invertible (block triangular)
  matrix.
* `New.exists_mulVec_eq_of_orthogonal`: for `J` hermitian and invertible, if the left invertible `F`
  and `n` have orthogonal columns, as many in all as `J` has rows, the orthogonal complement of `n`
  lies in the span of `F`.
* `New.genIndex_det_orthogonal_mul_submoduleIndex_sq`: Jacobi's identity between a lattice and its
  orthogonal complement; `New.Filling.jacobi_perp_discriminant` joins it with the previous result.
* `New.exists_fundamental_domain_classLattice`: the covolume of a lattice in `(E ⊗ ℝ)ⁿ` cut out by a
  finite adelic matrix and rescaled at the infinite places.
* `New.Filling.existsUnique_mul_mem_box`: suppose a group `Γ` shifts the coordinates of `G` in a
  triangular way by additive submonoids. Then the box over strict fundamental domains of these
  submonoids meets each coset `xΓ` exactly once.
* `New.Filling.exists_fundamental_domain_im_skew`: the covolume of the group
  `New.Filling.imSkewLattice` of rescaled purely imaginary integers of `E`, if `E` contains a
  primitive 5040th root of unity.

Notions from other files:
* `New.genIndex`: on units the inverse of the factor by which multiplication scales Haar measure,
  and `0` elsewhere; `New.submoduleIndex M M'`: the index of `M ∩ M'` in `M'`, as additive groups
  (`0` if infinite).
* `New.IsPrimitiveMatrix`: a matrix with entries in `R` and a left inverse with entries in `R`.
* `New.colLattice`: the `R`-module spanned by the columns of `M`; `New.preimageLattice`: the
  `R`-module of vectors `v` over `A` such that `M v` has entries in `R`.
* `New.Variety.classLattice g S Q`: the image, under the CM embedding followed by the linear map
  `Q`, of the group of `y` in `Eⁿ` such that the class of `g⁻¹ y` in `(𝔸_f/Ô)ⁿ` lies in `S`.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` and `New.Spanning.RemainingTerms.SiegelLemma` for sources.
-/

namespace New

/-! ## Indices, primitive matrices and Jacobi's identity -/

section LatticeComplement

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Submodule

variable {A : Type*} [CommRing A] {R : Subring A}
  {π σ τ ρ : Type} [Fintype π] [DecidableEq π] [Fintype σ] [DecidableEq σ]
  [DecidableEq τ] [Fintype ρ] {M D : Submodule R (τ → A)} {K K' : Submodule R (σ → A)}
  {H J : Matrix π π A} {m F : Matrix π σ A} {n : Matrix π τ A} (P : (τ → A) →ₗ[R] σ → A)

/-! ### Indices under a linear map and divisibility -/

/-! ### Orthogonal complements over a commutative ring -/

variable [Fintype τ]

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [ad : IsAdelic R] {l : Matrix τ π A}

include ad

/-! ### Determinants, saturation and orthogonal complements -/

omit [IsTopologicalRing A] [LocallyCompactSpace A] in
/-- For an adelic pair `R ⊆ A` and a left invertible matrix `m` over `A`, there is an invertible
`a` whose columns span `{y | m y integral}` over `R`, with `m * a` primitive over `R`. -/
lemma exists_preimageLattice_eq_colLattice (hm : HasLeftInv m) :
    ∃ a : GL σ A, preimageLattice R m = colLattice R a.val ∧ IsPrimitiveMatrix R (m * a.val) := by
  -- Some invertible `a` makes `m * a` integral with an integral left inverse `l`.
  obtain ⟨a, -, h_int, l, hl_int, hl⟩ := ad.isValuationPair.exists_isPrimitiveMatrix_mul hm
  refine ⟨a, le_antisymm ?_ (colLattice_le h_int.transpose), h_int, l, hl_int, hl⟩
  -- Conversely, if `m v` is integral then `v = a (l m v)`, as `l * m` is inverse to `a`.
  intro v (hv : m *ᵥ v ∈ intVectors R π)
  have h_inv : a.val * (l * m) = 1 := mul_eq_one_comm.1 (by rw [Matrix.mul_assoc, hl])
  exact ⟨l *ᵥ m *ᵥ v, hl_int.mulVec hv, by simp [h_inv]⟩

end LatticeComplement

/-! ## The quotient of a unimodular lattice by an isotropic sublattice -/

/-!
## Covolumes of scaled lattices and boxes of fundamental domains

Fundamental domains are strict: every point has exactly one translate in `F`.
-/

/-! ## Lattices with an integral Gram matrix -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Crystalline.ComparisonMap
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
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

section CrystallinePeriod

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.Amax _root_.WittVector _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.GRHReadable.New.Lift

variable {p : ℕ} [ThePrime p]

/-- Conditions on an A_inf-algebra structure on A_max: A_max is p-torsion-free and p-complete, p
divides the image of ξ, the image of τ becomes a unit in B_max (`New.Variety.IsPeriodRingPair`), p³
divides the image of μ, and the image of μ becomes a unit in B_max. Here μ = [ε] − 1
(`New.Period.mu`) and τ = [ε^{1/p}] − 1 (`New.Period.tau`), so that ξτ = μ. -/
class CrysPeriodAlgebra extends Algebra Ainf Amax, IsPeriodRingPair p Amax Bmax where
  /-- The image of μ in A_max is divisible by p³. -/
  p_cube_dvd_mu : (p : Amax) ^ 3 ∣ algebraMap mu
  /-- The image of μ in B_max is a unit. -/
  isUnit_mu : IsUnit (ofId Amax Bmax (algebraMap mu))

/-- The ring map O_C → A_max/𝔡(A_max) obtained by factoring A_inf → A_max/𝔡(A_max) through
Fontaine's surjection θ: A_inf → O_C. -/
def integersToPdQuotient [h : CrysPeriodAlgebra] : OC →+* Amax ⧸ pdIdeal Amax :=
  -- The kernel of `theta` is generated by `xi`, whose image is a multiple of `p ∈ pdIdeal Amax`.
  RingHom.liftOfSurjective theta theta_surjective
    ⟨algebraMap Ainf (Amax ⧸ pdIdeal Amax), fun _ ha ↦
      eq_zero_iff_mem.mpr
        (mem_of_dvd (pdIdeal Amax) (by grw [h.dvd_xi, theta_eq_zero_iff_xi_dvd.mp ha])
          h.p_mem_pdIdeal)⟩

end CrystallinePeriod

/-!
## The comparison map and its bijectivity for étale algebras over O_C[G]

* `New.Variety.crysThickening`: a test S goes to D_S, the p-adic completion of A_max ⊗ W(S^♭).
* `New.Variety.testToPdReduction`: the O_C-algebra map S → D_S/𝔡(D_S) with θ(x) ↦ 1 ⊗ x.
-/

section CrystallineEtale

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period _root_.CategoryTheory.ObjectProperty _root_.CommAlgCat _root_.ULift _root_.CategoryTheory.ULift _root_.RingHom _root_.GRHReadable.New.Variety.PadicTest
open _root_.WittVector hiding map_surjective

variable {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]

/-- The functor sending a p-adic test S to the p-adic completion of A_max ⊗_{A_inf} W(S^♭), a
p-torsion-free p-complete A_max-algebra. -/
def crysThickening : PadicTest ⥤ CrysTest Amax :=
  ObjectProperty.lift _ (tilt ⋙ periodAlg Amax) fun c : PadicTest ↦
    isCompleteTorsionFree_completion
      (isSMulRegular_tensor_witt h.regular c.isPerfectTorsionFree_tilt)

/-- The quotient map E → E/𝔡(E), natural in the p-torsion-free p-complete A_max-algebra E, as a map
of A_inf-algebras; A_inf acts on E through the algebra structure h and on E/𝔡(E) through θ and
`New.Variety.integersToPdQuotient`. -/
def toPdReduction :
    ObjectProperty.ι _ ⋙ restrictAlg Ainf Amax ⟶
      pdReduction integersToPdQuotient ⋙ restrictAlg Ainf OC where
  app E :=
    CommAlg.homOfRingHom (pdQuotientMk _) fun a ↦ by
      -- An element `a` of `Ainf` acts on `E ⧸ pdIdeal E` through `integersToPdQuotient (θ a)`, the
      -- image of `a` by the lift along `θ`. `erw`: the algebra structure needs unfolding.
      erw [eq_comm, RingHom.comp_apply, RingHom.comp_apply, liftOfSurjective_comp_apply]
      rfl

/-- For a p-adic test with ring S, the O_C-algebra map S → D/𝔡(D), where D is the p-adic completion
of A_max ⊗ W(S^♭): the inverse of the isomorphism O_C ⊗ W(S^♭) ≅ S
(`New.Variety.PadicTest.thetaIso`) followed by the map O_C ⊗ W(S^♭) → D/𝔡(D) induced by W(S^♭) → D
and `New.Variety.toPdReduction`. It sends θ(x) to the class of 1 ⊗ x
(`New.Variety.testToPdReduction_theta`). -/
@[irreducible]
def testToPdReduction : algFunctor ⟶ crysThickening ⋙ pdReduction integersToPdQuotient :=
  -- The `Ainf`-algebra map `W A → Amax ⊗ W A → periodAlg A`, to be applied to the tilt `A` of the
  -- test's ring `S`.
  let toAm :=
    baseChangeTranspose wittFunctor (periodAlg Amax)
      (wittFunctor.whiskerLeft ((algBaseChange Amax).whiskerLeft (algCompletion.of Amax p)))
  -- It is followed by reduction modulo `𝔡` and extended `OC`-linearly to `OC ⊗ W A ≅ S`.
  thetaIso.inv ≫
    (baseChangeTranspose ..).invFun
      (tilt.whiskerLeft toAm ≫ by exact crysThickening.whiskerLeft toPdReduction)

end CrystallineEtale

/-!
## Root systems of a unit form a line on p-torsion-free p-complete A_max-algebras

Here 𝔡(D) is the ideal `New.Variety.pdIdeal` of the x with n! ∣ x^n for all n, and a unit is taken
in D/𝔡(D).
-/

/-!
## The comparison on a chart étale over a torus

A root system of t is a character of ℚ≥0 with value t at 1.
-/

/-!
## Spanning of period cohomology by crystalline classes

Here S is a ring with a map r : R → S/𝔡(S), O_C is an R-algebra, A_max an S-algebra, and V a
subfunctor of a functor X on R-algebras.

* `New.Variety.crysComparison`, `New.Variety.toCrysPoints`: the comparison from p-torsion-free
  p-complete S-algebras to p-adic tests, and the map from V on p-adic tests to D ↦ V(D/𝔡).
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.PELThetaTori
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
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

variable {E : Type} [Field E] [CMBase E] {m : Type} [Fintype m]

variable (E)

namespace PEL

variable {E} (D : PEL E)

/-- Every class in `T` is killed by the level `𝔑` (the case `j = 0` of `mem_torsionBy_level`). -/
lemma dualTorsion_le_levelTorsion : D.dualTorsion ≤ D.levelTorsion.toAddSubgroup :=
  fun y hy ↦ D.mem_torsionBy_level 0 (Nat.zero_le D.exponentBound) y (by simpa using hy)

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

open _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Submodule _root_.GRHReadable.New.Variety _root_.Complex _root_.GRHReadable.Function _root_.Function _root_.NumberField _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.thetaSpace _root_.GRHReadable.New.IsAppellHumbert _root_.GRHReadable.New.PEL

/-! ### Lifts of torsion classes, the action of `𝓞 E` and theta tori -/

namespace ThetaTori

namespace PeriodMap

/-! ### Lattices over groups of torsion classes and their duals -/

/-! ### The bicharacter on `T` and the theta coordinates -/

end PeriodMap

end ThetaTori

namespace ThetaTori

namespace PeriodMap

end PeriodMap

end ThetaTori

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.ThetaFamilyRigidity
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.Pic end GRHReadable.New.Pic
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta objects of PEL moduli problems, their pull-backs, and rigidity over local rings

The moduli problem for a PEL datum `D : New.PEL E` is studied through one family `New.ThetaFamily`.
An object is rigid if it satisfies a constancy and spanning condition over Noetherian local rings.
Over a local Noetherian ring, rigidity yields a criterion for points in the kernel of the
polarisation to vanish. It also yields the identification of objects related by compatible
homomorphisms.

## Main definitions and results

* `New.ThetaFamily`: an abelian scheme with `𝓞 E`-action, theta coordinates and level points.
* `New.ThetaObject`: a point of the base; its abelian scheme, bundle and level points are
  pull-backs.
* `New.ThetaObject.FullLevelStructure`, `New.ThetaObject.FullLevelStructure.exists_pullback`:
  trivialisations of all torsion, and their pull-back along a local homomorphism to `ℂ`.
* `New.ThetaObject.HasSpanningCoords`: constant functions and spanning coordinates on every
  pull-back to a Noetherian local ring; such an object is called rigid.
* `New.ThetaObject.HasSpanningCoords.eq_zero_of_pairing_eq_zero`: a criterion, in characteristic
  `l`, for a point in the kernel of the polarisation to be zero.
* `New.ThetaObject.HasSpanningCoords.eq_and_comp_toFamily_eq_of_hom`: for two objects with the same
  map `𝓞 E → B`, a homomorphism that respects the action, the pairing and the level points
  identifies them.

Notions from other files:
* `New.PEL.levelTorsion`: the level module: the O_E-submodule of (𝔸_f / Ô)^rank of elements killed
  by the level 𝔑.
* `New.Pic.pairing`: for c in Pic A and T-points x, y of A, the class
  ⟨x, y⟩ = (x + y)^*c − x^*c − y^*c + 0^*c in Pic T.
* `New.Variety.IsSectionLift`: a map H⁰(L) → H⁰(L') that is pull-back along f followed by some
  isomorphism f^*L ≅ L'; `New.Variety.IsTranslationLift` is the case of a translation, L' = L.

## Relation to the literature

Known; see `Lib.Shimura.ThetaModuli.UniversalFamily`,
`Lib.Cohomology.ProjectiveLine.ConstantLineFormula` and `Lib.Shimura.IntegralModel.UniversalFamily`
for sources.
-/

noncomputable section

/-! ## Theta objects of a family and their pull-backs along base morphisms -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.NumberField _root_.GRHReadable.New.Variety _root_.CategoryTheory.Over _root_.GRHReadable.New.LineBundle _root_.CategoryTheory.Over.OverMorphism _root_.GRHReadable.Matrix _root_.Matrix _root_.AlgebraicGeometry.Spec _root_.GRHReadable.New.Pic

variable {E : Type} [Field E] [CMBase E] (D : PEL E)

/-- A family for the PEL data `D`: an abelian scheme `total` with `𝓞 E`-action over an
`𝓞 E`-scheme `S`, of relative dimension `New.Variety.abelianDim E D.Index`, with a line bundle
`lineBundle` whose coordinates separate points and with level points `levelPoints`. Over local
rings the coordinates are theta coordinates (`theta_law`), and the action on the Lie algebra
satisfies a rank one condition (`signature`). An affine point of `S` over `𝓞 E` is determined by
the coordinates of its level points (`eq_of_level_coords_eq`). No universal property is asked
for. -/
structure ThetaFamily (S : Scheme) (τ : S ⟶ Spec ⟨𝓞 E⟩) where
  /-- The total space `A`, a scheme over `S`. -/
  total : Over S
  /-- `total` is an abelian scheme over `S`. -/
  [isAbelianScheme : IsAbelianScheme total]
  /-- The action of `𝓞 E` on `total` by endomorphisms. -/
  [moduleObj : ModuleObj (𝓞 E) total]
  /-- The line bundle 𝒩 on `total`, with cover and coordinates indexed by `D.dualTorsion`. -/
  lineBundle : LineBundle total.left D.dualTorsion
  /-- `total` is proper over `S`, and `lineBundle` is a linear system whose coordinates separate
  the points of `total` over `S`. -/
  embeds : lineBundle.IsProjEmbedding total.hom
  /-- The level points: an `𝓞 E`-linear map from the 𝔑-torsion to the sections of `total`. -/
  levelPoints : D.levelTorsion →ₗ[𝓞 E] 𝟙_ (Over S) ⟶ total
  /-- The theta law: take any base change to a local ring. Restrict the pulled-back level points to
  `D.dualTorsion`. Then the coordinates of `lineBundle` are theta coordinates for the Lagrangian
  `D.lagrangian` and some bicharacter `c`. -/
  theta_law {B : Type} [CommRing B] [IsLocalRing B] (t : Spec ⟨B⟩ ⟶ S) {T : Over (Spec ⟨B⟩)}
      [AddObj T] [ModuleObj (𝓞 E) T] {q : (Over.map t).obj T ⟶ total}
      (h : IsGroupBaseChange t (B := T) q) : ∃ c : D.dualTorsion → AddChar D.dualTorsion B,
    IsThetaStructure (D.lagrangian.addSubgroupOf D.dualTorsion)
      (AddMonoidHom.comp (h.pullSection ∘ₗ levelPoints)
        (AddSubgroup.inclusion D.dualTorsion_le_levelTorsion))
      (embeds.isLinearSystem.pull q.left) c
  /-- The class of `lineBundle` satisfies the three identities of `PEL.HasClassLaws`. -/
  class_laws : D.HasClassLaws lineBundle.picClass
  /-- The signature condition: over a local ring there are coordinates at `0` in which `c` acts on
  the Lie algebra by a matrix `m c`, and `m (β̄ - b) - (β - b)` has its image on a line on which
  `𝓞 E` acts by scalars, through the structure map. -/
  signature (b : ℤ) {B : CommRingCat} (t : Spec B ⟶ S) [IsLocalRing B] :
      ∃ (V : total.left.Opens) (z : Fin (abelianDim E D.Index) → Γ(total.left, V))
          (m : 𝓞 E → Matrix (Fin (abelianDim E D.Index)) (Fin (abelianDim E D.Index)) B),
        IsLieChart total (ι := Fin (abelianDim E D.Index)) t V z m ∧
        HasSignature (preimage (t ≫ τ)).hom (Star.star D.β - b) (D.β - b) m
  /-- `total` is smooth over `S` of relative dimension `abelianDim E D.Index`. -/
  relative_dim : SmoothOfRelativeDimension (abelianDim E D.Index) total.hom
  /-- A point of `S` over `𝓞 E` with affine source is determined by its list, the coordinates of the
  level points. -/
  eq_of_level_coords_eq {B : CommRingCat} (t t' : Spec B ⟶ S) :
      t ≫ τ = t' ≫ τ →
      (∀ l : D.levelTorsion, lineBundle.pull (t ≫ (levelPoints l).left) = lineBundle.pull
        (t' ≫ (levelPoints l).left)) →
      t = t'

attribute [instance] ThetaFamily.moduleObj ThetaFamily.isAbelianScheme ThetaFamily.relative_dim

variable {D} {S S' Z : Scheme} (b : S' ⟶ S) {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))}
  {X : ThetaFamily D Z τ} {R : Type} {K : Type} [CommRing R]

/-! ### Objects and their data -/

/-- An object of the family X over a scheme T: a morphism from T to the base of X. -/
abbrev ThetaObject (_ : ThetaFamily D Z τ) (T : Scheme) : Type := T ⟶ Z

variable (x : ThetaObject X S) (y : ThetaObject X (Spec ⟨R⟩))

namespace ThetaObject

/-- The group scheme with O_E-action of an object x over S: the pull-back of the abelian scheme
of the family along x : S → base. -/
def groupScheme : Over S := pullback x X.total
  deriving AddObj, ModuleObj (𝓞 E), IsAbelianScheme

/-- The projection from the abelian scheme of an object x to that of the family X, as a morphism
over the base of X. -/
def toFamily : Over.map x x.groupScheme ⟶ X.total := (mapPullbackAdj x).counit X.total

/-- The projection `x.toFamily` is a base change of the abelian scheme of the family along `x` that
respects the group law and the `𝓞 E`-action. -/
lemma isGroupBaseChange : IsGroupBaseChange x x.toFamily := isGroupBaseChange_counit _

attribute [irreducible] groupScheme toFamily

/-- The line bundle, with its coordinates, on the abelian scheme of an object: the pull-back of the
bundle `X.lineBundle` of the family along the projection. -/
def lineBundle : LineBundle x.groupScheme.left D.dualTorsion := X.lineBundle.pull x.toFamily.left

/-- The level points of an object: the O_E-linear map from the 𝔑-torsion of (𝔸_f / Ô)ⁿ to
sections of its abelian scheme, pulled back from those of the family. -/
def levelPoints : D.levelTorsion →ₗ[𝓞 E] 𝟙_ (Over S) ⟶ x.groupScheme :=
  x.isGroupBaseChange.pullSection ∘ₗ X.levelPoints

/-! ### Pull-backs of objects -/

/-- The object x' is the pull-back of the object x along b: x' is x∘b. -/
abbrev IsPullbackAlong (x' : ThetaObject X S') (x : ThetaObject X S) : Prop := b ≫ x = x'

/-! ### Objects over a ring: full structures and logarithms on infinitesimal points -/

/-- For an object y over Spec R, the ring homomorphism O_E → R induced by y and the structure
morphism of the base of the family to Spec O_E. -/
def baseHom : 𝓞 E →+* R := (preimage (y ≫ τ)).hom

/-- A full structure on an object `y` over `R`: an injective `𝓞 E`-linear map from `(𝔸_f / Ô)ⁿ` to
the sections of `y.groupScheme` that extends the level points. The field `weil_pairing` prescribes
the commutator pairing: for each `ι : R → ℂ` there is a unit `ε` of `Ẑ` such that, for `m`-torsion
points `x`, `z`, lifts of the two translations to `y.lineBundle.pow m` commute on coordinates up to
a scalar `c` with `ι c = ψ_f (ε m ξ zᴴ x)`. -/
structure FullLevelStructure where
  /-- The `𝓞 E`-linear map from all torsion, `(𝔸f E / Ô E)ⁿ`, to the sections of `y.groupScheme`. -/
  torsionPoint : AdelicTorsion E D.Index →ₗ[𝓞 E] 𝟙_ (Over (Spec ⟨R⟩)) ⟶ y.groupScheme
  /-- The map `torsionPoint` is injective. -/
  injective : (⇑torsionPoint).Injective
  /-- The map `torsionPoint` extends the level points of `y`. -/
  levelPoints_eq (l : D.levelTorsion) : y.levelPoints l = torsionPoint l
  /-- For each `ι` there is a unit `ε` of Ẑ with this property: for `m`-torsion points `x`, `z`,
  lifts of the two translations to `y.lineBundle.pow m` commute on coordinate sections up to a
  scalar `c`, where `ι c = ψf (ε * m * xiForm D.ξ x z)`. -/
  weil_pairing (ι : R →+* ℂ) : ∃ ε : (Ô ℚ)ˣ, ∀ (m : ℕ) (x z : D.Index → 𝔸f E),
    m • torsionClass x = 0 → m • torsionClass z = 0 → ∃ c : R,
    ι c = ψf E (finAdeleIncl ℚ E ε * (m * xiForm D.ξ x z)) ∧
    ∀ Φ Ψ : Module.End R ((y.lineBundle.pow m).H0 R),
      IsTranslationLift (y.lineBundle.pow m) (torsionPoint (torsionClass x)) Φ →
      IsTranslationLift (y.lineBundle.pow m) (torsionPoint (torsionClass z)) Ψ →
      ∀ (h : (y.lineBundle.pow m).IsLinearSystem) (i : Fin m → D.dualTorsion),
        Φ (Ψ (coordSection h i)) = c • Ψ (Φ (coordSection h i))

end ThetaObject

end New

/-! ## Rigid objects; the theta structure of an object over a local ring -/

/-!
## Consequences of rigidity: the polarisation kernel and compatible maps

Two consequences of rigidity for objects of a family `New.ThetaFamily` of abelian schemes embedded
by theta coordinates, over a local noetherian ring.

For a class `c`, `c.atPoint y` is `y^* c`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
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

section SizeFunction

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Matrix.Norms.L2Operator

namespace New

variable {𝔰 : Shape} {y s : 𝔰.G₁} (a : Fin (𝔰.ϱ + 1))

/-- For real ρ, the set of y in G₁ such that every vector y⁻¹f_a of the moved frame has Euclidean
norm at most ρ. -/
def frameBox (ρ : ℝ) : Set 𝔰.G₁ := {y : 𝔰.G₁ | ∀ a : Fin (𝔰.ϱ + 1), ‖frameVector y a‖ ≤ ρ}

end New

end SizeFunction

/-!
## Norm bounds from a frame and its dual frame

* `New.realFrameGram_eq_inner`, `New.realFrameGram_mul_of_mem_besselFixer`,
  `New.realFrameGram_eq_frameMatrix_mul`, `New.norm_realFrameGram_le_mul`: the Gram matrix
  `New.realFrameGram` as products of moved frames, its behaviour under `New.Shape.Form.besselU`
  and `New.Shape.Form.besselFixer`, and a bound on its entries.
-/

namespace New

/-!
## Lattice basis, Gram matrix, link and the discriminant 𝗀

The space has the basis `e_a`; `x_i`, `z`; `e*_a` (indices `𝔰.BesselIndex`) and the Gram matrix
`T.splitGram`, which pairs `e_a` with `e*_a` and is `T` on the middle block.

* `New.link`: the relation on `X^⊥/X` defined by an isometry, built from the matrix
  `New.linkMatrix`.
-/

section LinkDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Filling

variable {R : Type*} [CommRing R] (𝔰 : Shape) [StarRing R] (p : Rˣ) (N : R)

variable {𝔰} {T : 𝔰.Form R} (γ : T.G)

/-- For Z of size ϱ+1 with leading minors D_l, the quantity |D_{ϱ+1}|² − N²|D_ϱ|², where |x|²
means x x̄. -/
def frameDisc (N : R) (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R) : R :=
  let d : R := leadingMinor Z 𝔰.top.castSucc
  Z.det * star Z.det - N ^ 2 * (d * star d)

/-- For γ in the unitary group, the matrix (f | γf) of the frame f and its image under γ, side by
side. -/
abbrev framePair : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) R :=
  (frameImage 1).fromCols (frameImage γ.val.val)

/-- The matrix with columns e₁, …, e_ϱ, γe₁, …, γe_ϱ. -/
abbrev isotropicFramePair : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) R :=
  (framePair γ).submatrix id (Sum.map castSucc castSucc)

/-! ### The Gram determinant of two frames -/

/-! ### The map to pairs of middle coordinates, and the link -/

/-- The matrix of the map t ↦ ([t], [γ⁻¹t]) from the space to two copies of X₀⊕Ez, where [·] takes
the middle coordinates. -/
def linkMatrix : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) 𝔰.BesselIndex R :=
  let m (x : T.G) : Matrix 𝔰.MiddleIndex 𝔰.BesselIndex R := x.val.val.toRows₂.toRows₁
  (m 1).fromRows (m γ⁻¹)

end LinkDefs

/-!
## Bessel systems: cut pairs, Schur bounds and local bounds

* `New.HasLocalBounds`: local bounds, a system of forms (`New.SieveSystem`) whose top form comes
  from `New.besselOrbitalIntegral`.
-/

section BesselSystem

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.Real _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.RealPlace

variable (𝔰 : Shape)

/-! ### Constants -/

variable {𝔰} (y : 𝔰.G₁) {I : Type} [Fintype I] [DecidableEq I] (W : 𝔰.G₁ → EuclideanSpace ℂ I)

/-! ### The scaled length and the bounds at a real place -/

/-- For a (ϱ+1)×(ϱ+1) complex matrix Z, the real number 𝗀(Z) = |det Z|² − |D_ϱ|², D_ϱ the
leading principal minor of order ϱ. -/
def RealPlace.gramDiscReal (Z : 𝔰.FrameMatrix) : ℝ := (frameDisc 1 Z).re

/-- The number (ρ^(9n)/𝗀)^(10⁵n⁴)·d²/(deg·c_G·(𝗀/2)^(k−1)), with n = ϱ+1, k = |κ|,
c_G = `New.Shape.openCellConst` and 𝗀 = `New.RealPlace.gramDiscReal (New.realFrameGram y)`, taken
at the matrix of the products h(f_a, y f_b) of the frame with its image under y. It bounds a mass in
`New.BesselSystem.IsOpenCellBound`, where deg is the degree of a Bessel system, d the dimension of
its value space and ρ a bound on the lengths of frame vectors. -/
def pairingBoundSq (y : 𝔰.G₁) (deg ρ d : ℝ) : ℝ :=
  (ρ ^ (9 * 𝔰.n) / gramDiscReal (realFrameGram y)) ^ (10 ^ 5 * 𝔰.n ^ 4) *
    (d ^ 2 / (deg * 𝔰.openCellConst * (gramDiscReal (realFrameGram y) / 2) ^ (𝔰.k - 1)))

/-! ### Bessel systems -/

end BesselSystem

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.GramSection
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.Shape end GRHReadable.New.Shape
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Gram section γ_Z of the frame Gram matrix map on the unitary group G₁

For `γ` in the unitary group `New.Shape.G₁`, let `Z(γ) = New.realFrameGram γ = Fᴴ J₁ γ F` be the
matrix of products of the frame `F = (e₁, …, e_ϱ, z)` with its translate by `γ`. Let
`Ω = New.Shape.openCell` be the open set of invertible `Z` for which `ξ(Z) = invCorner Z`, the last
diagonal entry of `Z⁻¹`, has absolute value less than `1`. The file writes down an explicit matrix
`γ_Z` for `Z ∈ Ω` and proves that it is real differentiable with polynomial bounds.

## Main definitions and results

* `New.RealPlace.sectionMatrix`: a matrix in two variables `Z`, `W`, equal to `γ_Z` at `W = Zᴴ`.
* `New.RealPlace.differentiableAt_sectionMatrix`,
  `New.RealPlace.norm_sectionMatrix_le_and_norm_fderiv_le`: the matrix is real differentiable in
  `Z`, with polynomial bounds for it and its derivative.
  `New.RealPlace.IsBoundedInCell.norm_sectionMatrix_le` asks for bounds at the point `Z` only.
* `New.RealPlace.gramSection`: on `Ω` the matrix is an isometry of `J₁`
  (`New.RealPlace.sectionMatrix_isometry`), so it is the matrix of an
  element `γ_Z` of `G₁` (`New.RealPlace.coe_gramSection`).
* `New.RealPlace.measurable_gramSection`: the section is measurable.
* `New.RealPlace.realFrameGram_gramSection`: `Z(γ_Z) = Z` for `Z ∈ Ω`.
* `New.RealPlace.exists_eq_mul_gramSection_mul`: by Witt's theorem, `Z(γ) = Z ∈ Ω` determines `γ` up
  to factors `unipotentOf q * embedH k`, which fix the frame, on both sides.

Notions from other files:
* `New.Shape.BesselIndex`: the index set of the basis `e₁, …, e_ϱ`, `x_k` (`k ∈ κ`), `z`,
  `e*₁, …, e*_ϱ`; `k₀ = New.Shape.k₀` is a distinguished index in `κ`.
* `New.Shape.J₁`: the Gram matrix of the hermitian form defining `G₁`, with `ϱ` hyperbolic pairs
  `e_a, e*_a`, the identity on the span `X₀` of the `x_k` (`k ∈ κ`), and `h(z, z) = -1`.
* `New.Shape.frameCols`, `New.Shape.dualFrameCols`: the matrices `F` and `F'` whose columns are the
  basis vectors `(e₁, …, e_ϱ, z)` and `(e*₁, …, e*_ϱ, x_{k₀})`.
* `New.Shape.FrameMatrix`: the complex `(ϱ+1) × (ϱ+1)` matrices; `New.Shape.top` is the last index.
-/

noncomputable section

/-!
## The matrix γ_Z on Ω and bounds for it and its derivative

The matrices have a second argument `W`, and `γ_Z` is the value at `W = Zᴴ`. Norms of matrices are
`L²` operator norms.
-/

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function _root_.Fin _root_.Matrix.Fin _root_.Metric _root_.Real _root_.Complex _root_.Function.Complex _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Shape

variable {𝔰 : Shape}

/-- For a (ϱ+1)×(ϱ+1) complex matrix Z, the last diagonal entry ξ(Z) of its inverse. -/
def invCorner (Z : 𝔰.FrameMatrix) : ℂ := Z⁻¹ 𝔰.top 𝔰.top

/-- The set Ω of invertible (ϱ+1)×(ϱ+1) complex matrices whose inverse has last diagonal entry of
absolute value less than 1. -/
def _root_.GRHReadable.New.Shape.openCell : Set 𝔰.FrameMatrix :=
  {Z : 𝔰.FrameMatrix | det Z ≠ 0 ∧ ‖invCorner Z‖ < 1}

/-- For a (ϱ+1)×(ϱ+1) complex matrix Z, the real number ν(Z)² = 1 − |ξ|², ξ the last diagonal
entry of Z⁻¹. -/
def oneSubNormSqInvCorner (Z : 𝔰.FrameMatrix) : ℝ := 1 - ‖invCorner Z‖ ^ 2

/-! ### The open set `Ω` -/

lemma mem_openCell {Z : 𝔰.FrameMatrix} : Z ∈ 𝔰.openCell ↔ det Z ≠ 0 ∧ ‖invCorner Z‖ < 1 := Iff.rfl

lemma invCorner_conjTranspose (Z : 𝔰.FrameMatrix) : invCorner Zᴴ = star (invCorner Z) := by
  simp [invCorner, ← conjTranspose_nonsing_inv]

/-- The number `𝗀(Z) = |det Z|² - |D_ϱ|²` (`gramDiscReal`, with `D_ϱ` the leading minor of order
`ϱ`) is a continuous function of `Z`. -/
@[fun_prop]
lemma continuous_gramDiscReal : Continuous (gramDiscReal : 𝔰.FrameMatrix → ℝ) := by
  fun_prop [gramDiscReal, frameDisc, leadingMinor]

lemma oneSubNormSqInvCorner_pos {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    0 < oneSubNormSqInvCorner Z := by
  simpa [oneSubNormSqInvCorner] using (mem_openCell.1 hZ).2

/-- For `Z` in Ω (`openCell`) the complex root `(1 - ξ(Z) ξ(Zᴴ)) ^ (1 / 2)` is the real square root
`ν(Z)` of `1 - |ξ(Z)|²`, where `ξ(Z) = invCorner Z` is the last diagonal entry of `Z⁻¹`. -/
@[simp]
lemma sqrt_eq_sqrt_oneSubNormSqInvCorner {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    (1 - invCorner Z * invCorner Zᴴ).sqrt = √(oneSubNormSqInvCorner Z) := by
  have h_eq : 1 - invCorner Z * invCorner Zᴴ = oneSubNormSqInvCorner Z := by
    simp [invCorner_conjTranspose, oneSubNormSqInvCorner, mul_conj']
  simp [h_eq, Complex.sqrt, sqrt_eq_rpow, ofReal_cpow (oneSubNormSqInvCorner_pos hZ).le]

/-! ### Differentiability -/

/-! ### Bounds -/

/-! ## The Gram section and double cosets over the open cell -/

open _root_.GRHReadable.New.IsHermitianInvolution

end New.RealPlace

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.MeanValue
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Shape end GRHReadable.New.Shape
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The mean value inequality over the Gram matrix of two frames

Let `G₁` be the real unitary group `New.Shape.G₁`, `e = (e₁, …, e_ϱ, z)` its frame, `R°` the fixer
of the frame, the product of the unipotent group `𝖴⁰ = New.Shape.Form.besselU0` and the compact
group `H = U(κ)`, and `γ_Z = New.RealPlace.gramSection Z` the section of the map that sends `γ` to
the matrix `Z` of the products of `e` with `γ e`, over the open set `Ω = New.Shape.openCell` of the
invertible `Z` whose inverse has last diagonal entry of absolute value less than `1`.

On the frames `y = γ e` the fibre measure of the Gram map is compared with Haar measure in
`New.LeGramFibre.mconv_fixerHaar_le`. This file bounds the same fibre measure from below, by `dZ`
times a measure on the frames whose products with `e` form the matrix `Z`. Such a frame is `y' Z`
with `y'` dual to `e`. The first `ϱ` vectors of `y'` are moved by `𝖴⁰`, and the part of the last one
in `X₀ = ℂ ^ κ` runs over a sphere.

One can find the measure on the frames over `Z` by letting both frames vary and dividing two
equalities of fibre measures, the one on pairs of frames, which are tuples of `2 (ϱ + 1)` vectors
with an invertible Gram matrix, by the one on frames. Here a fibre measure enters only through the
relation of being at most it (`New.LeFibreMeasure`); the measure over `Z` is computed directly in
coordinates as a lower bound, and the fibre measure on frames is used as an upper bound.

* `New.RealPlace.lintegral_eq_lintegral_sphereMass_mul_dualFrameOfGram`: Lebesgue measure on the
  tuples dual to the frame, in terms of their Gram matrix and of `R°`.
* `New.RealPlace.leGramFibre_gramSectionMeasure`: the law of `s γ_Z e`, with a density proportional
  to `New.RealPlace.gramDiscReal Z ^ (|κ| - 1)`, is at most the fibre measure.
* `New.RealPlace.lintegral_gramSection_le`: the mean value inequality for the integral of
  `f (s' γ_Z s)` over `s, s'` in `R°` and `Z` in `Ω`.

Notions from other files:
* `fixerHaar 𝔰`: the measure `du dh` on `R°`, with `u = unipotentOf q` for Lebesgue measure `dq` and
  `embedH h` for the Haar probability measure `dh` on `U(κ)`.
* `frameCols`, `dualCols`, `isotropicCols`, `definiteCols`, `freeCols`: the matrices with the
  columns `(e₁, …, e_ϱ, z)`, `e*_b`, `e_b`, `x_i`, and `(e_b, x_i)` respectively.
* `J₁`: the hermitian form on the space with the basis `e_b, x_i, z, e*_b`, which pairs `e_b` with
  `e*_b`, is the identity on `X₀` and is `-1` at `z`.
* `top`, `k`, `k₀`: the last index of the frame, the number `|κ|` and a chosen element of `κ`.
* `embedH h`: the element of `G₁` that acts by `h` on `X₀` and fixes the other basis vectors.
* `hermOfReal t`: the hermitian matrix with the real coordinates `t`.

## Relation to the literature

Part of the bound on the open cell for the Bessel integrals at a real place; see
`New.Spanning.Bessel.FillingData`. For fibre measures of the Gram map compare Siegel, Über die
analytische Theorie der quadratischen Formen, Ann. of Math. 36 (1935).
-/

noncomputable section

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.Shape _root_.ENNReal _root_.Complex _root_.Fin _root_.Matrix.Fin _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.FloorGroups

variable {𝔰 : Shape}

/-! ### The measure on the fixer of the frame -/

/-! ### Tuples dual to the frame -/

/-- The equivalence of `Fin j ⊕ Unit` with `Fin (j + 1)` that sends `inl b` to `b.castSucc` and the
point of `Unit` to `Fin.last j`. -/
def splitLast (j : ℕ) : Fin j ⊕ Unit ≃ Fin (j + 1) :=
  (Equiv.optionEquivSumPUnit _).symm.trans finSuccEquivLast.symm

/-- The matrix `joinCol (splitLast j) p`, made of the `j` columns of `p.1` followed by the vector
`p.2`, agrees with `p.1` in each column before the last. -/
@[simp]
theorem joinCol_castSucc {l : Type} [Fintype l] [DecidableEq l] {j : ℕ}
    (p : Matrix l (Fin j) ℂ × (l → ℂ)) (i : l) (b : Fin j) :
    joinCol (splitLast j) p i b.castSucc = p.1 i b := by
  simpa [splitLast] using joinCol_inl (splitLast j) p i b

/-- The matrix `joinCol (splitLast j) p`, made of the `j` columns of `p.1` followed by the vector
`p.2`, has the last column `p.2`. -/
@[simp]
theorem joinCol_last {l : Type} [Fintype l] [DecidableEq l] {j : ℕ}
    (p : Matrix l (Fin j) ℂ × (l → ℂ)) (i : l) : joinCol (splitLast j) p i (last j) = p.2 i := by
  simpa [splitLast] using joinCol_inr (splitLast j) p i

/-- For a hermitian matrix `T` of size `ϱ + 1` (a `FrameMatrix`), the tuple of the vectors
`e*_b + ½ ∑_a T_{ab} e_a`, `b < ϱ`, and `-z + ∑_a T_{a,last} e_a + √(1 + T_{last,last}) x_{k₀}`,
as the columns of a matrix whose rows are indexed by the basis `e_a, x_i, z, e*_a` (`BesselIndex`).
Here `x_{k₀}` is the chosen basis vector of `X₀`. The tuple is dual to the frame `(e₁, …, e_ϱ, z)`,
and it has the Gram matrix `T` if the number under the root is not negative
(`New.RealPlace.gram_dualFrameOfGram`). -/
def dualFrameOfGram (T : 𝔰.FrameMatrix) : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ :=
  joinCol (splitLast 𝔰.ϱ)
    (𝔰.dualCols + 𝔰.isotropicCols * ((2⁻¹ : ℂ) • T.submatrix castSucc castSucc),
      -Pi.single 𝔰.z 1 + 𝔰.isotropicCols *ᵥ (fun a : Fin 𝔰.ϱ ↦ T a.castSucc 𝔰.top) +
        𝔰.definiteCols *ᵥ √(1 + (T 𝔰.top 𝔰.top).re) • Pi.single 𝔰.k₀ 1)

@[fun_prop]
theorem continuous_dualFrameOfGram : Continuous (dualFrameOfGram (𝔰 := 𝔰)) := by
  unfold dualFrameOfGram
  fun_prop

/-- The mass `π ^ k r ^ (k - 1) / (k - 1)!` of the sphere `⟨x, x⟩ = r` in `ℂ ^ k` for the fibre
measure `dx / d⟨x, x⟩` if `r > 0`, and `0` if `r ≤ 0`. The mass is written as half of
`sphereDensity k r = 2 π ^ k r ^ (k - 1) / (k - 1)!`. -/
def sphereMass (k : ℕ) (r : ℝ) : ℝ≥0∞ :=
  (Set.Ioi 0).indicator (fun r : ℝ ↦ ENNReal.ofReal (sphereDensity k r / 2)) r

@[fun_prop]
theorem measurable_sphereMass (k : ℕ) : Measurable (sphereMass k) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioi

/-! ### The fibre measure on frames, over the matrix of products with the standard frame -/

end New.RealPlace

end
end GRHReadable
end


