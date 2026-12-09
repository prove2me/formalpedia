-- Prove2me | Definitions.hex_8e.hex_87.Def_GRHReadableT032
-- name    : GRHReadableT032
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:32:33.074152+00:00
-- url     : https://prove2.me/theorems/8e8731a5-9217-5877-b15e-d0841a54f529
-- title:
--   Definitions bundle GRHReadableT032 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 168 declarations of that development: 60 definitions, 4 inductive types or structures, 11 instances and 93 theorems. The definitions and types are `GRHReadable.Finset.StarStable`, `GRHReadable.New.CoeffRing`, `GRHReadable.New.DiscreteSeries.Bumps`, `GRHReadable.New.DiscreteSeries.intDiagonal`, `GRHReadable.New.DiscreteSeries.smear`, `GRHReadable.New.Fock.fockMatrixCoeff`, `GRHReadable.New.Fock.realWeil`, `GRHReadable.New.FockDualPair`, `GRHReadable.New.FockDualPair.centredParam`, `GRHReadable.New.FockDualPair.indexSign`, `GRHReadable.New.FockDualPair.varSign`, `GRHReadable.New.GlModule`, `GRHReadable.New.GlModule.E`, `GRHReadable.New.GlModule.IsCompactPrimitive`, `GRHReadable.New.GlModule.filtration`, `GRHReadable.New.GlModule.onRange`, `GRHReadable.New.IsBorelMatrix`, `GRHReadable.New.IsHolOfWeight`, `GRHReadable.New.IsSchwartzBruhat`, `GRHReadable.New.IsUnitaryRep`, `GRHReadable.New.Lift.DiagTensor`, `GRHReadable.New.Lift.DiagTensor.map`, `GRHReadable.New.Lift.DiagTensor.mk`, `GRHReadable.New.Lift.DiagTensor.pair`, `GRHReadable.New.Lift.FrobGroup`, `GRHReadable.New.Lift.FrobGroup.inr`, `GRHReadable.New.Lift.FrobGroup.snd`, `GRHReadable.New.Lift.FrobGroup.φ`, `GRHReadable.New.SmoothU`, `GRHReadable.New.Space.IsRatInvariant`, `GRHReadable.New.Space.IsThetaFunctional`, `GRHReadable.New.Space.archCoords`, `GRHReadable.New.Space.dataInner`, `GRHReadable.New.Space.finHeisenbergOp`, `GRHReadable.New.Space.firstMinimum`, `GRHReadable.New.Space.heisenbergRep`, `GRHReadable.New.Space.integrated`, `GRHReadable.New.Space.projOn`, `GRHReadable.New.Space.projReal`, `GRHReadable.New.Space.ratSum` and 24 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.SemilocalProducts`, `Lib.Adelic.Reduction.FirstMinimumShortBases`, `Lib.Adelic.Reduction.MinkowskiTheorems`, `Lib.Adelic.Unitary.GramMatrix`, `Lib.Adelic.Unitary.RationalPoints`, `Lib.DiscreteSeries.FlenstedJensen.Defs`, `Lib.DiscreteSeries.FlenstedJensen.RightDerivatives`, `Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`, `Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs`, `Lib.DiscreteSeries.Theta.FockDualPair`, `Lib.General.Algebra.FittingIdealsAndLengths`, `Lib.General.LinearAlgebra.MatricesNearIdentity`, `Lib.General.LinearAlgebra.MinorProducts`, `Lib.General.LinearAlgebra.PolarDecomposition`, `Lib.General.NumberTheory.CoefficientRings`, `Lib.PadicComparison.Primitive.PeriodCoefficients`, `Lib.PadicHodge.ArtinSchreierSequence`, `Lib.PadicHodge.Crystalline.HodgeTateJumps`, `Lib.PadicHodge.Kisin.KummerChartExistence`, `Lib.Weil.Construction.AdelicRepresentation`, `Lib.Weil.Construction.FiniteCocycle`, `Lib.Weil.Construction.FiniteMultiplier`, `Lib.Weil.Fock.Basic`, `Lib.Weil.Fock.PolynomialVectors`, `Lib.Weil.MixedModel.SchwartzBruhat`.
--
--   **Imports.** It imports the bundles `GRHReadableT022` and `GRHReadableT023` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT044`, `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT047`, `GRHReadableT048`, `GRHReadableT049`, `GRHReadableT050`, `GRHReadableT051`, `GRHReadableT052`, `GRHReadableT053`, `GRHReadableT055`, `GRHReadableT056`, `GRHReadableT057`, `GRHReadableT058` and `GRHReadableT059`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_a1.hex_7e.Def_GRHReadableT022
import Definitions.hex_20.hex_3e.Def_GRHReadableT023

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU
attribute [-simp] _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harish-Chandra parameters, c_λ, deg_λ, e_λ and holomorphic discrete series

This file collects the definitions behind the discrete series of `G = New.USign ε`. A Harish-Chandra
parameter `λ` is stored as the integer vector `l = 2λ`, and the root `e_i - e_j` is positive when
`l j < l i`. The file proves elementary identities for `ρ`, `λ + ρ` and `Λ = λ + ρ - 2ρ_c`, and for
the gap condition. It then sets up Borel matrices, weights and holomorphic functions of weight `u`
for the holomorphic discrete series.

## Main definitions and results

* `New.HCParam.HasGap`, `New.HCParam.HasLargeGap`: `λ` is regular, each `λ i` lies in
  `(n - 1) / 2 + ℤ`, and entries of `λ` with opposite signs `ε` are far apart, at least by the gap.
* `New.paramAddRho`, `New.HCParam.lowestKType`, `New.HCParam.casimirValue`, `New.weylDimensionPoly`:
  `λ + ρ`, `λ + ρ - 2ρ_c`, `|λ|² - |ρ|²` and the product of the positive roots at `λ` divided by
  `∏_{i < n} i!`.
* `New.weightMinors`, `New.HCParam.flenstedJensen`, `New.HCParam.dsCoeff`: a product of principal
  minors (`New.principalMinor`), Flensted-Jensen's integral of such products over `K`, and the
  function `c_λ` that it defines.
* `New.HCParam.formalDegree`, `New.HCParam.dsKernel`: `deg_λ = (∫ |c_λ|²)⁻¹` for the measure
  `New.haarU`, and `e_λ = deg_λ * conj c_λ`.
* `New.IsPosFirstOrder`, `New.IsKDominant`, `New.HasHolGap`: the indices of sign `1` come first; a
  weight does not increase within a block; a weight jumps up by at least `γ` from the first block to
  the second.
* `New.IsHolOfWeight`: a function on a product of copies of the group extends analytically to the
  products `h * b`, `b` invertible triangular, transforming under `b` by the character of weight
  `u`; an optional second sign vector restricts `h` and `b` to block diagonal matrices.

Notions from other files:
* `New.USign`: for a vector of signs `ε`, the unitary group `U(J)` of the diagonal matrix
  `J = New.signMatrix ε` with entries `ε i`.
* `New.principalMinor`: the determinant of the square submatrix on the indices with a given
  property.
* `New.haarU`: a measure on `U(J)` obtained from Lebesgue measure by a Cayley chart; a Haar measure
  for a hermitian involution `J`.

## Relation to the literature

The definitions are part of three known results, each treated in another file:
* Flensted-Jensen's function as the coefficient of the lowest K-type of a discrete series, in
  `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`;
* the lowest K-type and the Casimir value determine a discrete series coefficient, in
  `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`;
* the highest coefficient of a holomorphic discrete series and its reproducing property, in
  `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`.
-/

noncomputable section

/-!
## Harish-Chandra parameters, discrete series coefficients, formal degrees

* `New.maxCompactU`, `New.haarK`: the subgroup `K = G ∩ U(n)` and its Haar measure of mass one.
-/

section DiscreteSeriesDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Equiv _root_.Int _root_.Finset.Int _root_.ComplexConjugate _root_.Matrix.Norms.Operator

namespace New

/-! ### The Lie algebra and the exponential map -/

/-! ### Parameters and weights -/

/-! ### The compact subgroup -/

/-! ### Block diagonal parts, parameters and discrete series coefficients -/

export HCParam (kTypeNormSq HasGap lowestKType flenstedJensen dsCoeff formalDegree dsKernel)

end New

end DiscreteSeriesDefs

/-!
## Arithmetic of ρ, λ + ρ, Λ and the gap condition

Elementary facts about `ρ`, and, for a Harish-Chandra parameter `l = 2λ` with signs `ε i = ±1`
(`New.HCParam.HasGap`: distinct entries `≡ n - 1` mod 2, and `|l i - l j| ≥ 2h` whenever
`ε i ≠ ε j`), about `λ + ρ` and `Λ = New.HCParam.lowestKType l`.
-/

section RhoArithmetic

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {h h' : ℕ}

/-- For a parameter `l = 2λ` of some gap `h` (distinct entries congruent to `n - 1` mod 2, those at
indices with different signs `ε` at least `2h` apart), twice
`Λ = New.HCParam.lowestKType l` is `l + 2ρ_n - 2ρ_c`. Here `ρ_n` and `ρ_c` are the half sums of
the roots `e_i - e_j` with `l j < l i` and with `ε i ≠ ε j`, respectively `ε i = ε j`, and
`New.twoRho l r` is the sum of those roots for the relation `r`. -/
@[local grind .]
theorem two_mul_lowestKType (hg : l.HasGap h) (i : n) :
    2 * l.lowestKType i =
      l i + twoRho l (fun a b : n ↦ ε a ≠ ε b) i - twoRho l (fun a b : n ↦ ε a = ε b) i := by
  -- `twoRho` of all roots is the sum of its parts with different and with equal signs.
  have h_count (p : n → Prop) [DecidablePred p] :
      #{j : n | p j} = #{j : n | ε i ≠ ε j ∧ p j} + #{j : n | ε i = ε j ∧ p j} := by
    rw [← card_filter_add_card_filter_not (s := {j | p j}) (fun j ↦ ε i ≠ ε j)]
    simp [filter_filter, and_comm]
  have h_split : twoRho l ⊤ i =
      twoRho l (fun a b : n ↦ ε a ≠ ε b) i + twoRho l (fun a b : n ↦ ε a = ε b) i := by
    -- Apply `h_count` to the indices below and to those above `i`.
    simp only [twoRho, Pi.top_apply, Prop.top_eq_true, true_and]
    grind
  rw [lowestKType, mul_sub, two_mul_paramAddRho hg, h_split]
  ring

theorem HCParam.HasGap.neg (hg : l.HasGap h) : (-l).HasGap h where
  injective := neg_injective.comp hg.injective
  parity i := by grind [hg.parity i, Pi.neg_apply]
  gap i j h_ne := by simpa [abs_sub_comm, neg_add_eq_sub] using hg.gap i j h_ne

@[simp]
theorem lowestKType_neg (hg : l.HasGap h) : (-l).lowestKType = -l.lowestKType := by
  funext i
  -- Compare `2Λ = l + 2ρ_n - 2ρ_c` for `l` and for `-l`.
  grind [two_mul_lowestKType hg i, two_mul_lowestKType hg.neg i, twoRho_neg, Pi.neg_apply]

end New

end RhoArithmetic

/-!
## Borel matrices, K-dominance and holomorphic functions of weight u

An integer vector `o`, usually injective, orders the indices; weights are integer vectors.

* `New.IsBorelMatrix`, `New.diagChar`, `New.blockDiagAlg`, `New.diagTorus`: the matrices of the
  Borel subgroup for `o`, their characters, the algebra of block diagonal matrices and the map
  from tuples in the circle to diagonal elements of the group.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator

variable {n Φ : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) (o w : n → ℤ) (b : Matrix n n ℂ)
  [Fintype Φ] (u : Φ → n → ℤ)

/-- For an integer vector w and a complex square matrix b, the product over i of the diagonal
entries b_ii raised to the power w_i. -/
def diagChar : ℂ := ∏ i : n, b i i ^ w i

/-- The matrix b is invertible and block upper triangular for o: b_ij = 0 whenever o_j < o_i. For
injective o it is upper triangular in the order given by o. -/
def IsBorelMatrix : Prop := b.BlockTriangular o ∧ b.det ≠ 0

/-- The algebra of complex matrices commuting with diag(ε), that is the block diagonal matrices
for the signs ε. -/
def blockDiagAlg : Subalgebra ℂ (Matrix n n ℂ) := Subalgebra.centralizer ℂ {signMatrix ε}

/-- F on U(diag ε)^Φ is holomorphic of weight u: some function F' of tuples of matrices is analytic
at all products hb, with F'(hb) = ∏_τ `New.diagChar` (u τ) (b τ) · F(h). Here h is in the group, b
is invertible and o-triangular, and both commute with diag(ε'), which is no condition for the
default ε' = 1. -/
def IsHolOfWeight (F : (Φ → USign ε) → ℂ) (ε' : n → ℤˣ := 1) : Prop :=
  ∃ F' : (Φ → Matrix n n ℂ) → ℂ, ∀ (h : Φ → USign ε) (b : Φ → Matrix n n ℂ),
    (∀ τ : Φ, IsBorelMatrix o (b τ)) →
    (∀ τ : Φ, ↑(h τ : USign ε) ∈ blockDiagAlg ε' ∧ b τ ∈ blockDiagAlg ε') →
    letI z (τ : Φ) := h τ * b τ
    AnalyticAt ℂ F' z ∧ F' z = (∏ τ : Φ, diagChar (u τ) (b τ)) * F h

/-- For a tuple t of complex numbers of modulus one, the diagonal matrix diag(t) as an element
of U(diag ε). -/
def diagTorus (t : n → Circle) : USign ε :=
  ⟨IsUnit.unit (a := diagonal fun i ↦ t i) (by simp [Pi.isUnit_iff]),
    by simp [U, signMatrix, field, ← Circle.coe_inv_eq_conj]⟩

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# gl_n-modules, unitary representations of U(J) and a Casimir bound on K-highest vectors

This file treats representations of the unitary group `New.U J` (the matrices g with gᴴJg = J) and
modules over `gl n` (`New.GlModule`), where `E_ab` acts by `New.GlModule.E`. Signs `ε : n → ℤˣ` fix
the compact subgroup `K`. They split `gl n` into 𝔨, spanned by the `E_ab` with `ε_a = ε_b`, and 𝔭,
spanned by the others. An integer vector `l` (a `New.HCParam ε`, read as 2λ) orders the indices, and
`E_ab` raises when `l_b < l_a`. For a symmetric relation r on the indices, `New.twoRho l r` is the
sum of the roots e_a − e_b with r(a, b) that are positive for this order. `New.GlModule.casimirK` is
the sum of `E_ab E_ba` over the pairs with `ε_a = ε_b`. For the constant sign it is the full Casimir
operator of `gl n`. κ_λ = |λ|² − |ρ|² is `New.HCParam.casimirValue l`, where ρ in this formula is
the half sum of the positive roots.

## Main definitions and results

* `New.GlModule`: a module over the Lie algebra of complex matrices; `New.GlModule.E` is the action
  of an elementary matrix, `New.GlModule.casimir` and `New.GlModule.casimirK` are Casimir operators.
* `New.IsUnitaryRep`: a representation on a normed space that is strongly continuous, of polynomial
  growth, and preserves a positive definite hermitian form.
* `New.IsDerivedAction`, `New.GlModule.IsCoeffMap`: the module is the derivative of a
  representation, or of a family of linear maps indexed by the group, along `New.expU` (the matrix
  exponential).
* `New.IsUnitaryCasimirGe`: the inner product is invariant, ⟨E_ab v, w⟩ = ε_a ε_b ⟨v, E_ba w⟩, and
  the full Casimir operator is bounded below by κ_λ.
* `New.HCParam.IsKHighest.casimirK_eq_smul`: if `l.HasGap g`, the Casimir operator of 𝔨 acts on a
  K-highest vector by `New.HCParam.casimirKValue`.
* `New.HCParam.IsKHighest.sum_card_sq_add_mul_nonneg`: if `l.HasGap g`, the inner product is
  invariant and the full Casimir operator is bounded below by κ_λ, a nonzero K-highest vector of
  weight Λ + ν gives Σ_a (n² + ν_a(ν_a + l_a)) ≥ 0, that is, |ν|² + 2⟨ν, λ⟩ ≥ −n³.

## Relation to the literature

Lowest K-type and Casimir value are known to determine a discrete series coefficient, via analytic
vectors. See `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`.
-/

noncomputable section

/-!
## Modules over gl_n and unitary representations of unitary groups

* `New.HCParam.IsKHighest`, `New.HCParam.rootCone`: `K`-highest vectors and the cone of positive
  roots.
-/

section RepresentationDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Matrix.Norms.L2Operator

namespace New

/-- A gl_n(ℂ)-module structure on a complex vector space M: a linear map from n×n matrices to
endomorphisms of M that respects commutators. -/
structure GlModule (n M : Type*) [Fintype n] [AddCommGroup M] [Module ℂ M] where
  /-- The action: a linear map from complex `n × n` matrices to endomorphisms of `M`. -/
  ρ : Matrix n n ℂ →ₗ[ℂ] End ℂ M
  /-- The action takes the commutator of two matrices to the commutator of their operators. -/
  map_bracket (X Y : Matrix n n ℂ) : ρ (X * Y - Y * X) = ρ X * ρ Y - ρ Y * ρ X

variable {n : Type} [Fintype.{0} n] [DecidableEq n]
  {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]
variable {J : Matrix n n ℂ} (A : ℕ) (π : U J →* X →L[ℂ] X)
variable {ε : n → ℤˣ} (l : HCParam ε) (ι : M →ₗ[ℂ] X) (ρ : GlModule n M)

/-- The representation π of U(J) on X is strongly continuous with ‖π(g)‖ ≤ c‖g‖^A, and the
bounded form B is hermitian, positive definite and π-invariant. -/
structure IsUnitaryRep (B : X →L⋆[ℂ] X →L[ℂ] ℂ) where
  /-- `π` is strongly continuous: each orbit map `g ↦ π g x` is continuous. -/
  continuous (x : X) : Continuous (π · x)
  /-- The form `B` is invariant under `π`. -/
  invariant (g : U J) (x y : X) : B (π g x) (π g y) = B x y
  /-- The form `B` is hermitian. -/
  conj_symm (x y : X) : starRingEnd ℂ (B x y) = B y x
  /-- The form `B` is positive definite. -/
  pos : ∀ x ≠ (0 : X), 0 < (B x x).re
  /-- Polynomial growth: ‖π(g)‖ ≤ c‖g‖^A for a constant `c`, with the ℓ² operator norm of `g`. -/
  growth : ∃ c : ℝ, ∀ g : U J, ‖π g‖ ≤ c * ‖g.1.1‖ ^ A

-- A module is applied to a matrix: `ρ X` is the action of `X`.
instance instCoeFunGlModuleForallMatrixComplexEnd : CoeFun (GlModule n M) fun _ : GlModule n M ↦ Matrix n n ℂ → End ℂ M := ⟨(·.ρ)⟩

/-- For a gl_n-module and indices a, b, the endomorphism by which the elementary matrix E_{ab}
acts. -/
abbrev GlModule.E (a b : n) : End ℂ M := ρ (single a b 1)

/-- The vector x is killed by the compact raising operators for l: E_ab x = 0 whenever ε_a = ε_b
and l_b < l_a. -/
@[simp]
abbrev GlModule.IsCompactPrimitive (x : M) : Prop :=
  ∀ a b : n, ε a = ε b → l b < l a → ρ.E a b x = 0

end New

end RepresentationDefs

/-!
## Invariant inner products, twists and the filtration M_s

* `New.HCParam.casimirKValue`: the number |ν + ρ_c|² − |ρ_c|², with 2ρ_c given by `New.twoRho`.
-/

namespace New

variable {n : Type _} [Fintype n] [DecidableEq n]
  {M H : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (ρ : GlModule n M) {ε : n → ℤˣ} (l ν : HCParam (n := n) ε) (x : M)

namespace GlModule

variable (ε)

/-- The filtration M_s generated by x: M_0 = U(𝔨)x, the least subspace containing x stable under
the E_ab with ε_a = ε_b, and M_{s+1} = M_s + Σ E_ab M_s. -/
def filtration : ℕ → Submodule ℂ M
  | 0 => sInf {W : Submodule ℂ M | x ∈ W ∧ ∀ a b : n, ε a = ε b → W ∈ (ρ.E a b).invtSubmodule}
  | s + 1 => filtration s ⊔ ⨆ (a : n) (b : n), (filtration s).map (ρ.E a b)

end GlModule

end New

/-!
## Commutation relations and Casimir operators on the filtration

* `New.GlModule.casimirK_one_adTwist`: the full Casimir operator is unchanged by the twist
  `New.GlModule.adTwist`.
-/

namespace New.GlModule

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.SetLike _root_.Module _root_.Matrix.Module

variable {n : Type} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ} {ρ : GlModule n M} {x y : M} {s : ℕ} {a b : n} {c : ℂ}

/-! ### The filtration generated by a vector -/

@[local simp]
theorem E_mem_filtration_succ (hy : y ∈ ρ.filtration ε x s) :
    ρ.E a b y ∈ ρ.filtration ε x (s + 1) :=
  mem_sup_right (mem_iSup_of_mem a (mem_iSup_of_mem b (mem_map_of_mem hy)))

end New.GlModule

/-!
## Casimir values on K-highest vectors and the bound for weights Λ + ν

The Casimir operators evaluated on K-highest vectors (`New.HCParam.IsKHighest`: E_aa x = ν_a x, and
E_ab x = 0 when ε_a = ε_b and l_b < l_a).
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.New.smoothMatrixFunctions end GRHReadable.New.smoothMatrixFunctions
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Right derivatives and bump convolution for smooth functions on U(p,q)

The file develops differential calculus on `U(p,q) = New.USign ε = U(diag ε)`. A smooth function on
the group is by definition the restriction of a smooth function on the matrix space, so no manifold
structure is needed. Continuous functions are convolved with compactly supported smooth functions
(bumps).

## Main definitions and results

* `New.smoothMatrixFunctions`, `New.SmoothU`: smooth `E`-valued functions on matrices, and their
  restrictions.
* `New.rightDerivMatrix`, `New.rightDeriv`: `gl_n(ℂ)` acts on them by right derivatives. An element
  `Y` of the real Lie algebra `New.unitaryLie J` acts by `f ↦ (x ↦ df_x(x Y))`, and the action
  extends `ℂ`-linearly through the splitting `X = Y₁ + i Y₂` of `New.eq_unitaryLiePart_add_I_smul`.
* `New.DiscreteSeries.Bumps`, `New.DiscreteSeries.bumpDeriv`: the smooth compactly supported
  functions, and the action on them of `gl n` by right derivatives.
* `New.DiscreteSeries.smear`: for continuous `F`, the linear map `α ↦ (g ↦ ∫ y, α y⁻¹ • F (g * y))`.
* `New.DiscreteSeries.hasDerivAt_smear`, `New.DiscreteSeries.rightDeriv_smear`: a right derivative
  of the convolution falls on `α`.

Notions from other files:
* `New.USign`: for a vector of signs `ε`, the unitary group `U J` of the diagonal matrix
  `J = diag ε`, which is `New.signMatrix ε`. For `g` in the group, `g.val.val` is its matrix.
* `New.unitaryLie`: the Lie algebra of `U J`, the real vector space of complex matrices `X` with
  `Xᴴ * J + J * X = 0`.
* `New.expU`: for `X` in `New.unitaryLie J`, the matrix exponential of `X` as an element of `U J`.
* `New.GlModule`: a `gl_n(ℂ)`-module structure on a complex vector space `M`, that is, a linear map
  from `n × n` matrices to endomorphisms of `M` that respects commutators.

## Relation to the literature

They are used for the function of Flensted-Jensen, the coefficient of the lowest K-type of a
discrete series (see `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`), and for two known results:
Schur orthogonality, and the fact that coefficients of integrable discrete series are cusp forms
(see `Lib.DiscreteSeries.CuspKernel`).
-/

noncomputable section

/-! ## Right derivatives of smooth functions as a gl_n-module -/

namespace New

open _root_.Complex _root_.GRHReadable.Matrix _root_.Matrix _root_.NormedSpace _root_.Topology _root_.GRHReadable.New.U _root_.Matrix.Norms.L2Operator _root_.VectorField _root_.ContDiff _root_.Ring _root_.Module _root_.Matrix.Module

section

/-! ### Smooth functions and the exponential map -/

section SmoothMatrixFunctions

variable {n : Type} [Fintype n] [DecidableEq n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (n E) in
/-- The space of real-smooth functions from complex `n × n` matrices to `E`. -/
def smoothMatrixFunctions : Submodule ℂ (Matrix n n ℂ → E) where
  carrier := {f : Matrix n n ℂ → E | ContDiff ℝ ∞ f}
  add_mem' := ContDiff.add (n := ∞)
  zero_mem' := contDiff_const (n := ∞)
  smul_mem' c _ := ContDiff.const_smul (n := ∞) c

theorem smoothMatrixFunctions.differentiable_coe (f : smoothMatrixFunctions n E) :
    Differentiable ℝ f.val :=
  ContDiff.differentiable (n := ∞) f.property nofun

end SmoothMatrixFunctions

open _root_.GRHReadable.New.smoothMatrixFunctions _root_.GRHReadable.New.IsHermitianInvolution _root_.ContinuousLinearMap

section Exponential

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
@[simp]
theorem expU_zero : expU (0 : unitaryLie J) = (1 : U J) := by ext; simp

@[fun_prop]
theorem U.continuous_mat : Continuous fun g : U J ↦ (g.val.val : Matrix n n ℂ) := by fun_prop

@[fun_prop]
theorem continuous_expU [IsHermitianInvolution J] : Continuous (expU (J := J)) := by
  -- The topology of `U J` is induced from the matrices, where `exp` is continuous.
  let : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  exact continuous_U_iff_matrix.2 (exp_continuous.comp continuous_subtype_val)

end Exponential

attribute [local instance] LieRing.ofAssociativeRing

section Action

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ)
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The restriction to the group `U(diag ε)` of a smooth function on all matrices. -/
abbrev smoothMatrixFunctions.restrictU : smoothMatrixFunctions n E →ₗ[ℂ] USign ε → E :=
  LinearMap.funLeft ℂ E (fun g : USign ε ↦ g.val.val) ∘ₗ (smoothMatrixFunctions n E).subtype

/-- Smooth functions on `U(diag ε)`: the restrictions to the group of the smooth functions on all
matrices. -/
abbrev SmoothU : Submodule ℂ (USign ε → E) := LinearMap.range (restrictU ε E)

/-! ### The action induced on the range of a linear map -/

section Range

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {N : Type*} [AddCommGroup N] [Module ℂ N]

/-- The action induced on the range of a linear map `ι` whose kernel is stable under the action,
through `M ⧸ ker ι ≃ range ι`: `X` sends `ι x` to `ι (X x)` (see `GlModule.onRange_apply`). -/
@[irreducible] def GlModule.onRange (ρ : GlModule n M) (ι : M →ₗ[ℂ] N)
    (h_ker : ∀ X : Matrix n n ℂ, ι.ker ≤ ι.ker.comap (ρ X)) :
    GlModule n ι.range where
  ρ :=
    { toFun X := ι.quotKerEquivRange.conj (ι.ker.mapQ ι.ker (ρ X) (h_ker X))
      map_add' X Y := by
        ext y
        obtain ⟨x, rfl⟩ := ι.surjective_rangeRestrict y
        simp [LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image]
      map_smul' c X := by
        ext y
        obtain ⟨x, rfl⟩ := ι.surjective_rangeRestrict y
        simp [LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image] }
  map_bracket X Y := by
    ext y
    obtain ⟨x, rfl⟩ := ι.surjective_rangeRestrict y
    simp [LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image, map_bracket]

end Range

/-! ### The splitting of `gl_n(ℂ)` and derivatives along linear vector fields -/

/-! ### The action of `gl_n(ℂ)` by right derivatives -/

end Action

section Properties

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

@[fun_prop] theorem SmoothU.continuous (f : SmoothU ε E) : Continuous f.val := by
  obtain ⟨F, rfl⟩ := (restrictU ε E).surjective_rangeRestrict f
  exact (differentiable_coe F).continuous.comp continuous_mat

end Properties

end

end New

/-! ## Convolution with bump functions and its right derivatives -/

section BumpConvolution

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ContinuousLinearMap _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator

namespace New.DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- The smooth complex functions with compact support on `U(diag ε)`. -/
abbrev Bumps : Submodule ℂ (SmoothU ε ℂ) where
  carrier := {β : ↥(SmoothU ε ℂ) | HasCompactSupport β.val}
  add_mem' := HasCompactSupport.add
  zero_mem' := HasCompactSupport.zero
  smul_mem' _ _ := HasCompactSupport.smul_left

variable {ε}

/-- For continuous `F` and a smooth compactly supported `α`, the function `y ↦ α y⁻¹ • F y` on
`U(diag ε)` is integrable for the invariant measure. -/
theorem integrable_bump_inv_smul (F : USign ε → E) (α : Bumps ε)
    (hF : Continuous F := by fun_prop) :
    Integrable fun y : USign ε ↦ α.val.val y⁻¹ • F y :=
  (α.prop.comp_homeomorph (.inv _)).smul_right.integrable

/-- Convolution with the continuous function `F`: the linear map that sends `α` to the function
`g ↦ ∫ y, α y⁻¹ • F (g * y)`. -/
@[simps]
def smear (F : USign ε → E) (hF : Continuous F := by fun_prop) : Bumps ε →ₗ[ℂ] USign ε → E where
  toFun α g := ∫ y : USign ε, α.val.val y⁻¹ • F (g * y)
  map_add' := by
    simp [add_smul, integral_add, funext_iff,
      fun g β ↦ integrable_bump_inv_smul (fun y ↦ F (g * y)) β]
  map_smul' := by simp [mul_smul, integral_smul, funext_iff]

end New.DiscreteSeries

end BumpConvolution

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MinorProducts
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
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

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.ComplexConjugate _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n]
  {w o : n → ℤ} {x b b' : Matrix n n ℂ} {p : n → Prop} {c : ℤ} {d : n → ℂ} [DecidablePred p]

/-! ### The functions `New.weightMinors w` -/

omit [DecidableEq n] in
/-- Every entry `w i` of an integer vector lies between `-∑ j, |w j|` and `∑ j, |w j|`, so these
two sums can serve as the bounds `a`, `b` in `New.weightMinors_eq_det_zpow_mul_prod`. -/
theorem DiscreteSeries.neg_sum_abs_le_and_le_sum_abs (w : n → ℤ) (i : n) :
    -∑ j : n, |w j| ≤ w i ∧ w i ≤ ∑ j : n, |w j| :=
  abs_le.1 (single_le_sum (fun j _ ↦ abs_nonneg (w j)) (mem_univ i))

/-- For invertible `x` and integers `a`, `b` with `a ≤ w i ≤ b` for all `i`: the product of
principal minors `m_w(x) = weightMinors w x` is `x.det ^ a` times the product over the levels
`a < t ≤ b` of the principal minor of `x` on `{i | t ≤ w i}`. -/
theorem weightMinors_eq_det_zpow_mul_prod (hx : x.det ≠ 0) (a b : ℤ)
    (hw : ∀ i : n, a ≤ w i ∧ w i ≤ b) :
    weightMinors w x = x.det ^ a * ∏ t ∈ Ioc a b, principalMinor x (t ≤ w ·) := by
  obtain ⟨h_sub_pos, h_sub_nonpos, h_sub⟩ : Ioc 0 a ⊆ Icc (-|a|) (|a| ⊔ b) ∧
      Ioc a 0 ⊆ Icc (-|a|) (|a| ⊔ b) ∧ Ioc a b ⊆ Icc (-|a|) (|a| ⊔ b) := by grind
  -- For `t ≤ a` the minor is `x.det` and for `b < t` it is `1`. So the factors of `weightMinors`
  -- are `1` outside the interval `[-|a|, max |a| b]`.
  have h_low (t : ℤ) (ht : t ≤ a) : principalMinor x (t ≤ w ·) = x.det := by
    grind [principalMinor_of_forall]
  have h_high (t : ℤ) (ht : b < t) : principalMinor x (t ≤ w ·) = 1 := by
    grind [principalMinor_of_forall_not]
  have h_supp : (fun t : ℤ ↦ principalMinor x (t ≤ w ·) / ite (t ≤ 0) x.det 1).mulSupport ⊆
      Icc (-|a|) (|a| ⊔ b) := by
    refine Function.mulSupport_subset_iff'.2 fun t ht ↦ ?_
    grind
  -- The factor at `t` is `x.det` if `0 < t ≤ a`; otherwise it is the minor if `a < t ≤ b`
  -- (else `1`), divided by `x.det` if `a < t ≤ 0`.
  have h_factor (t : ℤ) : principalMinor x (t ≤ w ·) / ite (t ≤ 0) x.det 1 =
      ite (t ∈ Ioc 0 a) x.det 1 / ite (t ∈ Ioc a 0) x.det 1 *
        ite (t ∈ Ioc a b) (principalMinor x (t ≤ w ·)) 1 := by
    grind
  -- The powers of `x.det` from `Ioc 0 a` and `Ioc a 0` (one is empty) combine to `x.det ^ a`.
  have h_pow : x.det ^ #(Ioc 0 a) / x.det ^ #(Ioc a 0) = x.det ^ a := by
    simp [← zpow_natCast, ← zpow_sub₀ hx]
  rw [weightMinors, finprod_eq_prod_of_mulSupport_subset _ h_supp,
    prod_congr rfl fun t _ ↦ h_factor t]
  simp only [prod_mul_distrib, prod_div_distrib, prod_ite_mem, inter_eq_right.2 h_sub_pos,
    inter_eq_right.2 h_sub_nonpos, inter_eq_right.2 h_sub, prod_const, h_pow]

/-- The product of principal minors `m_w` is complex analytic at every invertible matrix. -/
lemma analyticAt_weightMinors (hx : x.det ≠ 0) : AnalyticAt ℂ (weightMinors w) x := by
  -- Near `x` the determinant does not vanish, so there `weightMinors w` is a power of the
  -- determinant times a finite product of principal minors, which is differentiable.
  let S : ℤ := ∑ j, |w j|
  have h_det : ∀ᶠ y in nhds x, y.det ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) hx
  have h_formula : (fun y ↦ y.det ^ (-S) * ∏ t ∈ Ioc (-S) S, principalMinor y (t ≤ w ·)) =ᶠ[nhds x]
      weightMinors w := h_det.mono fun _ hy ↦
    (weightMinors_eq_det_zpow_mul_prod hy _ _ (neg_sum_abs_le_and_le_sum_abs w)).symm
  refine (analyticAt_of_eventually_differentiableAt (h_det.mono fun y hy ↦ ?_)).congr h_formula
  -- Expand the determinants as polynomials in the entries; the product is indexed by a subtype
  -- for `fun_prop`.
  simp_rw [← (Ioc (-S) S).prod_coe_sort, principalMinor_eq_det, det_apply'] at hy ⊢
  fun_prop (disch := tauto)

@[simp]
theorem weightMinors_const (hx : x.det ≠ 0) (c : ℤ) :
    weightMinors (fun _ : n ↦ c) x = x.det ^ c := by
  simp [Ioc_self, weightMinors_eq_det_zpow_mul_prod hx c c]

/-- For invertible `x` and a diagonal matrix with non-zero entries `d i`, multiplying `x` by the
diagonal on the left multiplies the product of principal minors `weightMinors w x` by
`∏ i, d i ^ w i`. -/
@[simp]
lemma weightMinors_diagonal_mul (hx : x.det ≠ 0) (hd : ∀ i : n, d i ≠ 0) :
    weightMinors w (diagonal d * x) = (∏ i : n, d i ^ w i) * weightMinors w x := by
  -- Write both sides by `weightMinors_eq_det_zpow_mul_prod` as products over the levels `t`. A
  -- diagonal factor multiplies each principal minor by its own minor, and `d i` occurs in the
  -- minors of the levels `t ≤ w i`.
  set S : ℤ := ∑ j, |w j|
  have h_bound : ∀ i : n, -S ≤ w i ∧ w i ≤ S := neg_sum_abs_le_and_le_sum_abs w
  have h_single (i : n) : d i ^ w i = d i ^ (-S) * ∏ t ∈ Ioc (-S) S, ite (t ≤ w i) (d i) 1 := by
    have h_levels : {t ∈ Ioc (-S) S | t ≤ w i} = Ioc (-S) (w i) := by grind
    rw [← prod_filter, h_levels, prod_const, ← zpow_natCast, ← zpow_add₀ (hd i),
      Int.card_Ioc_of_le _ _ (h_bound i).1, add_sub_cancel]
  have h_minor (t : ℤ) : principalMinor (diagonal d * x) (t ≤ w ·) =
      (∏ i, ite (t ≤ w i) (d i) 1) * principalMinor x (t ≤ w ·) := by
    rw [principalMinor_mul (by grind [diagonal_apply])]
    simp [principalMinor_eq_det, ← diagonal_one, apply_ite]
  have h_det : (diagonal d * x).det ≠ 0 := by simp [prod_eq_zero_iff, hd, hx]
  simp_rw [weightMinors_eq_det_zpow_mul_prod h_det _ _ h_bound, det_mul, det_diagonal, h_minor,
    weightMinors_eq_det_zpow_mul_prod hx _ _ h_bound, h_single, prod_mul_distrib, prod_zpow,
    mul_zpow, prod_comm (s := Ioc (-S) S), mul_mul_mul_comm]

@[simp]
theorem weightMinors_one : weightMinors w 1 = 1 := by simp [weightMinors]

@[simp]
theorem weightMinors_diagonal (hd : ∀ i : n, d i ≠ 0) :
    weightMinors w (diagonal d) = ∏ i : n, d i ^ w i := by
  simpa using weightMinors_diagonal_mul (x := 1) (by simp) hd

/-! ### Invertible triangular matrices -/

end New

/-! ## Fischer's inequality for principal minors of positive semidefinite matrices -/

/-!
## Expansions in minors

The Cauchy–Binet formula and the Laplace expansion of a determinant along a block of columns, both
read off from the standard basis of an exterior power, and a bound for the complementary minors of
the Laplace expansion by the Cauchy–Binet formula and Hadamard's inequality.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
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
# Maximal compact subgroup, block diagonal matrices and equivariance of minors

For signs `ε`, let `J = New.signMatrix ε`. `New.USign ε` is the unitary group of `J`,
`New.maxCompactU ε` is its subgroup of unitary matrices, `New.blockDiagAlg ε` is the algebra of
matrices that commute with `J`, and `New.blockDiagPart ε x` is the block diagonal part of `x`.

## Main definitions and results

* `New.mem_blockDiagAlg`, `New.blockDiagPart_eq`: `New.blockDiagAlg ε` consists of the block
  diagonal matrices, and `New.blockDiagPart ε x` is `(x + J * x * J) / 2`.
* `New.mem_maxCompactU`: an element of the group is unitary exactly when it is block diagonal.
* `New.fderiv_eq_on_blockDiagAlg`: a complex derivative at `1` is determined on `New.blockDiagAlg ε`
  by the derivatives along one-parameter subgroups of `New.maxCompactU ε`.
* `New.IsKDominant.weightMinors_mul_borel`, `New.IsKDominant.weightMinors_oppBorel_mul`: let `o` be
  an injective order, `w` dominant within each block of `ε` (`New.IsKDominant`), `x` invertible and
  `b` invertible and block diagonal (`New.blockDiagAlg ε`). Multiplying `x` on the right by an upper
  triangular `b`, or on the left by a lower triangular `b`, multiplies `weightMinors w x` by
  `diagChar w b`.

Notions from other files:
* `New.weightMinors w g`: the coefficient of a highest vector of weight `w`, that is the product
  over all integers `t` of the principal minor of `g` on `{i | t ≤ w i}`, each factor with `t ≤ 0`
  divided by `det g`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension` for sources.
-/

namespace New

section MaximalCompact

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.DiscreteSeries _root_.NormedSpace _root_.Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

theorem DiscreteSeries.mem_blockDiagAlg_iff_commute {x : Matrix n n ℂ} :
    x ∈ blockDiagAlg ε ↔ Commute (signMatrix ε) x := by
  simp [blockDiagAlg, Subalgebra.mem_centralizer_iff, commute_iff_eq]

/-- With `J = signMatrix ε`, the diagonal matrix with entries `ε i`, the block diagonal part of `x`,
that is the matrix of the entries `x i j` with `ε i = ε j`, is `(x + J * x * J) / 2`. -/
theorem blockDiagPart_eq (x : Matrix n n ℂ) :
    blockDiagPart ε x = (2⁻¹ : ℂ) • (x + signMatrix ε * x * signMatrix ε) := by
  -- entrywise: `(1 + ε i * ε j) / 2` is `1` if `ε i = ε j` and `0` otherwise
  ext i j
  have h_entry : (signMatrix ε * x * signMatrix ε) i j = (ε i : ℤ) * (ε j : ℤ) * x i j := by
    simp [signMatrix, mul_right_comm]
  rw [Matrix.smul_apply, Matrix.add_apply, h_entry]
  obtain hi | hi := Int.units_eq_one_or (ε i) <;> obtain hj | hj := Int.units_eq_one_or (ε j) <;>
    simp [blockDiagPart, hi, hj, ← two_mul]

/-- A matrix lies in `New.blockDiagAlg ε` exactly when its entry at `(i, j)` vanishes whenever
`ε i ≠ ε j`. -/
@[local simp]
theorem mem_blockDiagAlg {x : Matrix n n ℂ} :
    x ∈ blockDiagAlg ε ↔ ∀ i j : n, ε i ≠ ε j → x i j = 0 := by
  rw [mem_blockDiagAlg_iff_commute, commute_iff_eq]
  simp [← ext_iff, signMatrix, mul_comm, imp_iff_not_or, Units.ext_iff]

/-- For the constant signs `1` there is one block, so every matrix is block diagonal. -/
@[simp]
theorem mem_blockDiagAlg_one {x : Matrix n n ℂ} : x ∈ blockDiagAlg 1 := by simp

/-- The matrix inverse of an element `g` of `U(diag ε)` is `J * gᴴ * J`, where
`J = signMatrix ε`. -/
theorem U.inv_coe_eq_mul_conjTranspose_mul (g : USign ε) :
    (g : Matrix n n ℂ)⁻¹ = signMatrix ε * (g : Matrix n n ℂ)ᴴ * signMatrix ε := by
  simp [← coe_inv IsHermitianInvolution.mul_self]

/-- The map sending a tuple of complex numbers of modulus one to its diagonal matrix in
`U(diag ε)` is continuous. -/
@[fun_prop]
theorem continuous_diagTorus : Continuous (diagTorus ε) := continuous_U_iff_matrix.mpr (by fun_prop)

/-- The Haar measure `New.haarK ε` on `New.maxCompactU ε` has total mass one. -/
instance instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK : IsProbabilityMeasure (haarK ε) := ⟨haarMeasure_self⟩

deriving instance IsHaarMeasure, IsMulRightInvariant for haarK


/-! ### Products with a block diagonal matrix -/

@[simp]
theorem blockDiagPart_of_mem {x : Matrix n n ℂ} (hx : x ∈ blockDiagAlg ε) :
    blockDiagPart ε x = x := by
  ext i j
  by_cases h_sign : ε i = ε j <;> simp [blockDiagPart, h_sign, mem_blockDiagAlg.mp hx i j]

/-- Taking the block diagonal part commutes with left multiplication by a block diagonal matrix
`x`. -/
@[simp]
theorem blockDiagPart_mul_left {x : Matrix n n ℂ} (hx : x ∈ blockDiagAlg ε) (y : Matrix n n ℂ) :
    blockDiagPart ε (x * y) = x * blockDiagPart ε y := by
  -- `x` commutes with `signMatrix ε`, so it comes out of the formula `blockDiagPart_eq`
  have hx_comm : signMatrix ε * x = x * signMatrix ε := mem_blockDiagAlg_iff_commute.mp hx
  rw [blockDiagPart_eq, blockDiagPart_eq, ← Matrix.mul_assoc (signMatrix ε) x y, hx_comm]
  simp only [Matrix.mul_assoc, mul_smul_comm, mul_add]

/-- Taking the block diagonal part commutes with right multiplication by a block diagonal matrix
`x`. -/
@[simp]
theorem blockDiagPart_mul_right {x : Matrix n n ℂ} (hx : x ∈ blockDiagAlg ε) (y : Matrix n n ℂ) :
    blockDiagPart ε (y * x) = blockDiagPart ε y * x := by
  -- `x` commutes with `signMatrix ε`, so it comes out of the formula `blockDiagPart_eq`
  simp only [blockDiagPart_eq, Matrix.mul_assoc, (mem_blockDiagAlg_iff_commute.mp hx).eq,
    smul_mul_assoc, add_mul]

/-- Taking the block diagonal part commutes with left and with right multiplication by a block
diagonal matrix `x`. -/
@[simp]
theorem blockDiagPart_mul {x : Matrix n n ℂ} (hx : x ∈ blockDiagAlg ε) (y : Matrix n n ℂ) :
    blockDiagPart ε (x * y) = x * blockDiagPart ε y ∧
    blockDiagPart ε (y * x) = blockDiagPart ε y * x :=
  ⟨blockDiagPart_mul_left hx y, blockDiagPart_mul_right hx y⟩

@[simp]
theorem blockDiagAlg.inv_mem {x : Matrix n n ℂ} (hx : x ∈ blockDiagAlg ε) :
    x⁻¹ ∈ blockDiagAlg ε := by
  rw [mem_blockDiagAlg_iff_commute, ← x.zpow_neg_one]
  exact Matrix.Commute.zpow_right (mem_blockDiagAlg_iff_commute.mp hx) (-1)

end MaximalCompact

/-!
## Holomorphic functions of a weight and products of minors

`New.IsHolOfWeight ε o u F` says that `F`, a function of a family of elements of `U(diag ε)` indexed
by `Φ`, extends analytically to the products `h * b` with `b` invertible and triangular for the
order `o` (`New.IsBorelMatrix`) and block diagonal for optional signs `ε'` (by default `1`, which
imposes no condition). The extension is `F h` times `∏ τ, New.diagChar (u τ) (b τ)`, where
`New.diagChar w b = ∏ i, b i i ^ w i`.
-/

section MinorEquivariance

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteSeries _root_.Matrix.Norms.L2Operator

attribute [fun_prop] analyticAt_fst analyticAt_snd analyticAt_weightMinors
  ContinuousLinearMap.analyticAt

end MinorEquivariance

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.GramMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Gram matrix of a space is invertible and hermitian; group elements from isometries

Let `E` be a number field and `s : n → ℤˣ` a family of signs. The standard form `New.stdForm E s`
is its own inverse. It is hermitian when `E` has a CM type (`CMType E`), and then the Gram matrix
of a space is invertible and hermitian. For a CM field, matrices that preserve the standard form
give elements of the adelic unitary group.

## Notation

* `New.𝔸 E`: the adeles of `E`, with the diagonal embedding `New.toAdele : E →+* 𝔸 E`, given at
  the infinite places by the chosen CM type of `E`.
* `New.stdForm E s`: the diagonal adelic matrix with the signs `s` at the infinite places and `1`
  at the finite places.
* `New.Space E n s`: a matrix `J` over `E` with an invertible adelic matrix `x` such that
  `xᴴ * J.map toAdele * x` is `New.stdForm E s`.
* `New.G E s`: the adelic unitary group of the standard form; `New.G.adeleMatrix` is the matrix of
  an element.

## Main definitions and results

* `New.Space.isUnit_J`, `New.Space.isHermitian_J`: `J` is invertible and hermitian.
* `New.G.ofMatrix`: the group element given by a matrix that preserves the standard form.
-/

section SpaceGram

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

namespace Space

lemma map_J_inv_mul_map_J (V : Space E n s) : V.J⁻¹.map toAdele * V.J.map toAdele = 1 := by
  have h_det : IsUnit V.J.det := (isUnit_iff_isUnit_det V.J).mp V.isUnit_J
  simp [← Matrix.map_mul, nonsing_inv_mul V.J h_det]

lemma map_J_inv (V : Space E n s) :
    V.J⁻¹.map toAdele = V.x.val * stdForm E s * V.x.valᴴ := by
  have h_gram_mul_stdForm : V.x.valᴴ * V.J.map toAdele * V.x.val * stdForm E s = 1 := by
    rw [V.gram_point, stdForm_mul_self]
  have h_right_inv : V.J.map toAdele * (V.x.val * stdForm E s * V.x.valᴴ) = 1 := by
    rw [← mul_assoc, mul_eq_one_comm]
    simpa only [mul_assoc] using h_gram_mul_stdForm
  exact left_inv_eq_right_inv V.map_J_inv_mul_map_J h_right_inv

end Space

end New

end SpaceGram
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.PolarDecomposition
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions
attribute [-simp] _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Gram–Schmidt, tight frames, polar decomposition in U(p,q), forms representing one

This file collects four topics of linear algebra. The first is a Gram–Schmidt process
whose change of basis is block triangular for a weight on the columns. The second concerns tight
frames of `ℂ^Φ` made of vectors of the lattice `𝔞₀` attached to a CM field. The third is the polar
decomposition in the unitary group of a diagonal sign form, with properties of accretive matrices.
The last gives a condition under which a Hermitian form takes the value `1` on a subspace.

## Main definitions and results

* `New.exists_orthonormal_mul`: the columns of a complex matrix with a left inverse
  (`New.HasLeftInv`) become orthonormal after right multiplication by an invertible matrix `b` that
  is block triangular for a given weight `wt` on the columns: `b i j = 0` whenever `wt j < wt i`.
* `New.IsTightFrame`: vectors of `𝔞₀`, with multiplicities, that form a tight frame of `ℂ^Φ`.
* `New.exists_polar`: `g = k * z` with `k` unitary and `z` positive definite and an exponential.
* `New.isAccretive_blockDiagPart_inv_mul`: the block diagonal part of `g` is invertible and
  `(blockDiagPart ε g)⁻¹ * g` is accretive.
* `New.exists_mem_dotProduct_mulVec_eq_one`: a Hermitian form on `ℂ^m` that is not negative
  semidefinite on a subspace takes the value `1` on that subspace.

Notions from other files:
* `New.signMatrix ε`: the diagonal matrix of the signs `ε`; `New.USign ε` is its unitary group, the
  invertible complex matrices `g` with `gᴴ * signMatrix ε * g = signMatrix ε`.
* `New.unitaryLie J`: the Lie algebra of this group for `J = signMatrix ε`: the real vector space
  of complex matrices `X` with `Xᴴ * J + J * X = 0`; `New.expU X` is `exp X` in the group.
* `Matrix.IsAccretive z`: the matrix `z + zᴴ` is positive definite.
* `New.WeilData E`: data on a CM field `E`; only its finite idele `α` is used here.
-/

/-! ## Gram–Schmidt with a block triangular change of basis -/

/-!
## Tight frames in the lattice 𝔞₀

For a CM field `E` with CM type `Φ` (`New.CMType`) and the finite idele `α` of `New.WeilData`,
`𝔞₀ = E ∩ α Ô` is a lattice in `ℂ^Φ`; `New.Ô` is the ring of integral finite adeles.
-/

/-! ## Polar decomposition in U(p,q) and accretive matrices -/

section PolarDecomposition

open _root_.GRHReadable.New _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.MatrixOrder _root_.CFC _root_.GRHReadable.New.IsHermitianInvolution _root_.GRHReadable.New.U

variable {n : Type _} [Fintype n] [DecidableEq n]

open _root_.Matrix in
/-- The accretive matrices, those with `z + zᴴ` positive definite, form a neighbourhood of each
accretive matrix `z`. -/
theorem Matrix.IsAccretive.setOf_mem_nhds {z : Matrix n n ℂ} (hz : z.IsAccretive) :
    {y : Matrix n n ℂ | y.IsAccretive} ∈ nhds z := by
  -- `y` is accretive exactly when the real spectrum of `y + star y` lies in the open set
  -- `(0, ∞)`, and the spectrum is upper hemicontinuous.
  have h_spec : UpperHemicontinuous fun y : Matrix n n ℂ ↦ spectrum ℝ (y + star y) :=
    (upperHemicontinuous_spectrum ℝ _).comp (continuous_id.add continuous_star)
  have h_iff (y : Matrix n n ℂ) : y.IsAccretive ↔ spectrum ℝ (y + star y) ⊆ Set.Ioi 0 := by
    simp [IsAccretive, ← star_eq_conjTranspose, ← isStrictlyPositive_iff_posDef, Set.subset_def,
      CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos]
  filter_upwards [h_spec z (Set.Ioi 0) (isOpen_Ioi.mem_nhdsSet.2 ((h_iff z).1 hz))] with y hy
  exact (h_iff y).2 (isOpen_Ioi.mem_nhdsSet.1 hy)

open _root_.Matrix in
/-- If `z` is accretive (`z + zᴴ` positive definite) and `w` assigns integer weights to the indices,
then `weightMinors w z` is non-zero. Here `weightMinors w z` is the product over `t : ℤ` of the
principal minor of `z` on `{i | t ≤ w i}`, each factor with `t ≤ 0` divided by `det z`. -/
@[simp]
theorem Matrix.IsAccretive.weightMinors_ne_zero {z : Matrix n n ℂ} (hz : z.IsAccretive)
    (w : n → ℤ) : weightMinors w z ≠ 0 := by
  have h_minor (t : ℤ) : principalMinor z (fun i ↦ t ≤ w i) ≠ 0 :=
    det_ne_zero (hz.submatrix (by simp))
  have h_denom (t : ℤ) : (if t ≤ 0 then z.det else 1) ≠ 0 := by grind [det_ne_zero]
  exact finprod_ne_zero fun t ↦ div_ne_zero (h_minor t) (h_denom t)

open _root_.Matrix in
/-- If `z` is accretive (`z + zᴴ` positive definite) and `k` has non-zero determinant, then
`kᴴ * z * k` is accretive. -/
@[simp]
lemma Matrix.IsAccretive.conjTranspose_mul_mul {z k : Matrix n n ℂ} (hz : z.IsAccretive)
    (hk : k.det ≠ 0) : (kᴴ * z * k).IsAccretive := by
  simpa [IsAccretive, mul_assoc, mul_add, add_mul] using
    PosDef.conjTranspose_mul_mul_same hz (mulVec_injective_of_det_ne_zero hk)

open _root_.Matrix in
/-- If `k⁻¹ * z` is accretive (its sum with its conjugate transpose is positive definite), then `z`
has non-zero determinant and `z⁻¹ * k` is accretive. -/
theorem Matrix.IsAccretive.det_ne_zero_and_inv_mul {z k : Matrix n n ℂ}
    (h_accr : (k⁻¹ * z).IsAccretive) : z.det ≠ 0 ∧ (z⁻¹ * k).IsAccretive := by
  obtain ⟨hk_det, hz_det⟩ : k.det ≠ 0 ∧ z.det ≠ 0 := by simpa using h_accr.det_ne_zero
  -- With `y = z⁻¹ * k` the inverse of `k⁻¹ * z`, the accretive `yᴴ * (k⁻¹ * z) * y` equals `yᴴ`,
  -- and `yᴴ` has the same hermitian part as `y`.
  have h_adj : (z⁻¹ * k)ᴴ.IsAccretive := by
    simpa [hk_det, hz_det, mul_assoc] using
      h_accr.conjTranspose_mul_mul (k := z⁻¹ * k) (by simp [hk_det, hz_det])
  exact ⟨hz_det, by simpa [IsAccretive, add_comm] using h_adj⟩

/-- For g in `USign ε`, the unitary group of the diagonal form with signs ε, the block diagonal
part B of g (the entries g_ij with ε_i = ε_j) is invertible and B⁻¹ g is accretive: the sum of
B⁻¹ g and its conjugate transpose is positive definite. -/
@[simp]
theorem New.isAccretive_blockDiagPart_inv_mul {ε : n → ℤˣ} (g : USign ε) :
    (blockDiagPart ε g).det ≠ 0 ∧ ((blockDiagPart ε g)⁻¹ * g).IsAccretive := by
  -- With `J = signMatrix ε` the block diagonal part is `(g + J g J) / 2` and `J g J = g⁻¹ᴴ`, so
  -- `g⁻¹ * blockDiagPart ε g = (1 + g⁻¹ g⁻¹ᴴ) / 2` is positive definite; now invert it.
  have h_pos : ((1 / 2 : ℂ) • (1 + g.val.val⁻¹ * g.val.val⁻¹ᴴ)).PosDef :=
    (PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose _)).smul one_half_pos
  have h_conj : signMatrix ε * g.val.val * signMatrix ε = g.val.val⁻¹ᴴ := by
    simp [inv_coe_eq_mul_conjTranspose_mul, isHermitian.eq, mul_assoc]
  exact IsAccretive.det_ne_zero_and_inv_mul
    (PosDef.isAccretive (by simpa [blockDiagPart_eq, h_conj, mul_add] using h_pos))

end PolarDecomposition

/-! ## Hermitian forms that represent one -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.MinkowskiTheorems
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Prod _root_.Complex _root_.Int _root_.Finset.Int _root_.GRHReadable.Matrix _root_.Matrix _root_.Int.Matrix _root_.Real _root_.Function _root_.Metric

namespace New.Core

variable (E : Type _) [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]

/-! ### Isometries, determinants and powers of two at infinity -/

variable {E}

/-- An invertible matrix with entries in `E` has, over the adeles, a determinant of absolute value
`1`: this is the product formula for `det Y`. -/
@[simp↓]
lemma ideleAbs_det_map_toAdele (Y : GL n E) : ideleAbs (Y.map toAdele).det = 1 := by
  rw [Y.map_det toAdele, ideleAbs_toAdele]

/-! ### Successive minima -/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

/-! ### Counting rational points -/

end New.Core

end MinkowskiSecond

/-! ## Rational elements scaled into a compact set of adeles -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.RationalPoints
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rational points and vectors of spaces under sums, moves and block embeddings

Elementary facts on adelic unitary groups and hermitian spaces.

* `New.U.mem_range_sum_left`, `New.U.mem_range_sum_right`: which unitary matrices for a block
  diagonal form come from one block.
* `New.Space.mem_Gamma_iff_range`: `g` is a rational point iff `x g x⁻¹` has rational entries.
* `New.Space.witt`: Witt's theorem for the form of a space.
* `New.Space.stdForm_vecAtPoint`: in the coordinates of the point, the form `J` becomes
  `New.stdForm`.

A space `V` (`New.Space`) is a rational matrix `J` with an adelic point `x` such that `xᴴ J x` is
the standard form of signs `s`; `New.G E s` is the adelic unitary group of that form. Rational
unitary matrices and rational vectors are read in these coordinates by `V.ratEmbed γ = x⁻¹ γ x`,
with image `V.Γ`, and `V.vecAtPoint y = x⁻¹ y`.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places; `g.adeleMatrix` is the adelic matrix of `g`.
* `New.Space.sum`, `New.Space.reindex`, `New.Space.move`: the block diagonal sum of two spaces, the
  relabelling of the indices, and the space `(J, x a)` for `a` in G.
* `New.signedSpace`: the standard space with matrix diag(s), defined when E has a primitive 5040th
  root of unity (`New.HasPrimitiveRoot5040`).

## Relation to the literature

Witt's extension theorem for hermitian forms is classical; `New.Space.witt` is its matrix form
`New.witt` applied to the matrix of a space.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Topology

namespace New

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}

/-! ### Block embeddings and continuity -/

namespace Space

variable {E : Type*} [Field E] [CMType E] (V : Space E n s) (W : Space E m t)

/-! ### Rational points and vectors of a space -/

attribute [local simp] _root_.GRHReadable.New.Space.mem_Gamma_iff_range
/-- The standard form on the coordinates `x⁻¹ y`, `x⁻¹ z` of rational vectors `y`, `z` at the point
`x` of `V` is the image of `yᴴ J z` in the adeles. -/
lemma stdForm_vecAtPoint (y z : n → E) :
    star (V.vecAtPoint y) ⬝ᵥ stdForm E s *ᵥ V.vecAtPoint z =
      toAdele (star y ⬝ᵥ V.J *ᵥ z) := by
  have h_star : star (toAdele ∘ y) = toAdele ∘ star y := funext fun i ↦ by simp
  calc _ = star (toAdele ∘ y) ⬝ᵥ V.J.map toAdele *ᵥ (toAdele ∘ z) := by
        simp [star_mulVec_dotProduct, vecAtPoint, map_J, mul_assoc]
    _ = _ := by rw [h_star]; simp [RingHom.map_dotProduct, RingHom.map_mulVec, Function.comp_def]

/-- A rational vector is determined by its coordinates at the point of the space. -/
lemma vecAtPoint_injective : Function.Injective V.vecAtPoint := fun y z h ↦
  (toAdele (E := E)).injective.comp_left
    (Matrix.mulVec_injective_of_isUnit V.x⁻¹.isUnit (by simpa [vecAtPoint] using h))

/-! ### Sums, relabelling and moves -/

end Space

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FirstMinimumShortBases
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero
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

/-- The additive map sending y ∈ E^n to the archimedean components of x⁻¹y (`V.vecAtPoint y`), with
x the point of V, as a vector in a Euclidean space indexed by the infinite places and `n`. Its norm
is the length of y. -/
def archCoords : (n → E) →+ EuclideanSpace ℂ (InfinitePlace E × n) :=
  AddMonoidHom.mk'
    (fun y : n → E ↦ WithLp.toLp 2 fun p : InfinitePlace E × n ↦ (V.vecAtPoint y p.2).1 p.1)
    (by aesop)

/-- The first minimum cut off at 1: `λ = min(1, inf ‖y‖)`, where `y` runs over the nonzero vectors
of the lattice `V.baseLattice` and `‖y‖` is the norm of `V.archCoords y`. -/
def firstMinimum : ℝ :=
  sInf (insert 1 ((fun y : n → E ↦ ‖V.archCoords y‖) '' {y ∈ V.baseLattice | y ≠ 0}))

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

/-- A number `l` is at most the first minimum of `V`, cut off at `1`, iff it is at most `1` and at
most the length `‖V.archCoords y‖` of every nonzero vector `y` of the lattice `V.baseLattice`. -/
lemma le_firstMinimum_iff {l : ℝ} :
    l ≤ V.firstMinimum ↔
      l ≤ 1 ∧ ∀ y : n → E, y ∈ V.baseLattice → y ≠ 0 → l ≤ ‖V.archCoords y‖ := by
  have h_bdd : BddBelow
      (insert 1 ((fun y : n → E ↦ ‖V.archCoords y‖) '' {y | y ∈ V.baseLattice ∧ y ≠ 0})) :=
    BddBelow.insert 1 ⟨0, Set.forall_mem_image.2 fun _ _ ↦ norm_nonneg _⟩
  rw [firstMinimum, le_csInf_iff h_bdd (Set.insert_nonempty _ _)]
  simp only [Set.forall_mem_insert, Set.forall_mem_image, Set.mem_ofPred_eq, and_imp]

@[simp]
lemma firstMinimum_le_one : V.firstMinimum ≤ 1 := (le_firstMinimum_iff.mp le_rfl).1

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
-- module Solutions.GRHReadable.Lib.Weil.Construction.FiniteMultiplier
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Finite Heisenberg datum, its lattice vacuum and the finite multiplier

This file treats the finite part of the standard Heisenberg model on vectors `ι → 𝔸f E` of finite
adeles of a CM field `E`. The elements `j`, `α` and the character `υ` come from `New.WeilData`, and
`New.ψf` is the standard character. We write `Ô` for `New.Ô E`, `ψ₀` for the complex character
`New.stdLattice.selfDualAddChar E`, z ↦ `ψf (j α ᾱ z)`, `x* y` for `star x ⬝ᵥ y`, and `c₀` for the
integral element `WeilData.traceOne` of `E`, which satisfies `c₀ + star c₀ = 1`. This file builds
the finite Heisenberg datum and its vacuum on the standard lattice. It defines the finite multiplier
`Δ_f` through saturating matrices and proves its laws on the finite unitary group `New.Gf`. It also
proves a lemma that fixes a sign by a congruence modulo `4`.

## Main definitions and results

* `New.stdLattice.isVacuum_finVac`: `New.stdLattice.finVac` is a vacuum (`New.Heisenberg.IsVacuum`)
  for `New.stdLattice.finHeisenberg`. The convolution identity follows from
  `New.stdLattice.finVac_add` and the self-duality of the lattice.
* `New.glMultiplier`, `New.glMultiplier_mul_diagGL_mul`: the multiplier on `GL_ι(𝔸_f)` and its value
  in terms of elementary divisors, from which its laws are read off.
* `New.finMultiplier`: its restriction to the finite unitary group `New.Gf`, with
  `New.finMultiplier_inv`, `New.norm_finMultiplier_sq`, `New.upsilon_mul_finMultiplier` and
  `New.finMultiplier_eq_of_supportedOn`.

Notions from other files:
* `New.WeilData`: Weil data on a CM field E with a primitive 5040th root of unity, so that E/E⁺ is
  unramified at the finite places. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0 for every τ in the
  CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed integers Ô are
  self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at uniformisers of
  the places w with w = w̄.
* `New.Heisenberg.IsVacuum`: a vacuum for β and μ is a continuous, integrable, even, real function e
  with e(0) = 1 and ∫ e(z)e(x−y−z)β(z,y)β(z+y,x) dμ(z) = e(y)e(x).

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-!
## A sign from a real sum of roots of unity over orbits of order four

`New.eq_one_of_apply_apply_eq_neg` determines a sign from a Gauss-type sum by a congruence modulo
`4`.
-/

namespace New.stdLattice

/-!
## The standard lattice, the character ψ₀ and the finite Heisenberg datum

* `New.stdLattice.semichar`, `New.stdLattice.finVac`: the function `x ↦ ψ₀ (c₀ x* x / 2)`, and the
  same function set to `0` off the lattice.
-/

section FiniteHeisenberg

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.AddChar _root_.AddChar _root_.Circle _root_.GRHReadable.New.WeilData

/-! ### The lattice and the character -/

/-! ### The vacuum and the Heisenberg datum -/

end FiniteHeisenberg

/-!
## The twisted lattice indicator as a vacuum

* `New.stdLattice.mem_stdLattice_iff_selfDualAddChar`, `New.integral_selfDualAddChar_stdLattice`:
  the lattice is self-dual for `selfDualAddChar (y* x)`, so `y ↦ selfDualAddChar (x* y)` integrates
  over it to `1` or `0` as `x` lies in it or not.
-/

section FiniteVacuum

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.New.Heisenberg

variable {E ι : Type*} [Field E] [CMType E]

variable [Fintype ι]

omit [Fintype ι] in
lemma smul_mem_stdLattice {x : ι → 𝔸f E} {r : 𝔸f E} (hr : r ∈ Ô E) (hx : x ∈ stdLattice E ι) :
    r • x ∈ stdLattice E ι := fun i ↦ mul_mem hr (hx i)

/-! ### The vacuum and self-duality -/

end FiniteVacuum

end New.stdLattice

/-!
## The finite multiplier Δ_f and its laws

The finite part `Δ_f` of the multiplier that normalises the Weil representation. For `g` in
`GL_ι(𝔸_f)` choose `u` with `u Ô^ι = Ô^ι ∩ g⁻¹ Ô^ι`; then `Δ_f g = χ_f (det u)`, where
`χ_f = υ |·|^(-1/2)` and `υ` is the splitting character of the Weil data `New.WeilData`.

* `New.IsSaturating`, `New.IsSaturating.exists_isSaturating`: the relation between `g` and `u`, in a
  form that makes sense over any subring of a ring, and the existence of `u`.
* `New.glMultiplier`, `New.IsSaturating.glMultiplier_eq`, `New.glMultiplier_mul_of_mem`: the
  multiplier on `GL_ι(𝔸_f)`; it does not depend on `u` and is bi-invariant under `GL_ι(Ô)`.
* `New.glMultiplier_mul_diagGL_mul`: its value in terms of the elementary divisors of `g`.

Notions from other files:
* `New.cutGL`: For an idempotent e of the commutative ring A, the endomorphism g ↦ e·g + (1−e)·1 of
  GL_n(A).
-/

namespace New.stdLattice

end New.stdLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.SemilocalProducts
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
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

section LocalComponents

open _root_.RestrictedProduct

variable {E : Type} [Field E] [NumberField E] (P : Finset (FinPlace E))

/-- The ring homomorphism sending a finite adele to its components at the places of the finite
set `P`. -/
@[simps!]
noncomputable def evalPlaces : 𝔸f E →+* LocProd P := RingHom.pi fun w ↦ evalAt w.1

open scoped _root_.Classical in
/-- Extension by zero: the additive and multiplicative map from the product of the completions
`E_w`, `w ∈ P`, to the finite adeles, with component `0` outside `P`. -/
noncomputable def adeleOfLocal : LocProd P →ₙ+* 𝔸f E where
  toFun y :=
    inclusion _ _ (𝓖 := Filter.principal Pᶜ) (by simp)
      (RestrictedProduct.mk (fun w ↦ if h : w ∈ P then y ⟨w, h⟩ else 0) (by aesop))
  map_mul' x y := by
    congrm ⟨fun w ↦ ?_, _⟩
    by_cases h : w ∈ P <;> simp [h]
  map_zero' := by
    congrm ⟨fun w ↦ ?_, _⟩
    by_cases h : w ∈ P <;> simp [h]
  map_add' x y := by
    congrm ⟨fun w ↦ ?_, _⟩
    by_cases h : w ∈ P <;> simp [h]

@[fun_prop]
lemma continuous_adeleOfLocal : Continuous (adeleOfLocal P) := by
  classical
  -- `adeleOfLocal P` factors through the restricted product for the principal filter of `Pᶜ`, which
  -- has the subspace topology of the product; there each component is a projection or `0`.
  have h_components : Continuous fun (y : LocProd P) (w : FinPlace E) ↦
      if h : w ∈ P then y ⟨w, h⟩ else 0 := continuous_pi fun w ↦ by split <;> fun_prop
  exact (continuous_inclusion (R := LocField) (by simp)).comp
    (continuous_rng_of_principal.2 h_components)

@[fun_prop]
lemma continuous_evalPlaces : Continuous (evalPlaces P) :=
  continuous_pi fun w ↦ continuous_evalAt w.val

@[simp]
lemma evalPlaces_adeleOfLocal (x : LocProd P) : evalPlaces P (adeleOfLocal P x) = x :=
  funext fun w ↦ dite_eq_left w.prop

end LocalComponents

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

open _root_.GRHReadable.New.Filling _root_.NumberField _root_.NumberField.FinitePlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.Pi _root_.MeasureTheory.Pi _root_.Pointwise _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors _root_.ENNReal _root_.Function _root_.Pi.Function _root_.GRHReadable.Finset _root_.Finset

variable {E : Type} [Field E] [NumberField E] (S : Finset (FinPlace E))

/-! ### Zeta function and measure -/

/-! ### The generalized index and the product formula -/

/-! ### The involution -/

/-- The finite set `S` of finite places of `E` is stable under complex conjugation. -/
abbrev _root_.GRHReadable.Finset.StarStable [IsCMField E] : Prop := Fact (∀ w ∈ S, star w ∈ S)

end SemilocalPlace

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Fock model of the Weil representation of U(ε) at a real place

For signs ε : ι → {±1}, this file builds the Fock model of the Weil representation of the unitary
group U(ε) = `New.USign` ε. The polynomial vectors v_P(x) = P(ζ(x)) exp(−|x|²/2), where ζ =
`New.Fock.holomorphicCoord` ε conjugates the positive coordinates, lie in the Fock space. Products
along splittings of the coordinates and over real places are compatible with polynomial vectors.

## Main definitions and results

* `New.Fock.realMultiplier`, `New.Fock.norm_realMultiplier_le`: the multiplier of the Weil
  representation, the conjugate of the negative minor, is bounded by ‖u‖^{|ι|}.
* `New.Fock.realAction`: the unitary group `U(ε)` acts on the datum in the sense of
  `New.Heisenberg.MultiplierAction`, with multiplier `New.Fock.realMultiplier` (the conjugate
  determinant of the negative block) and cocycle `1`.
* `New.Fock.fockSpace`, `New.Fock.realWeil`, `New.Fock.realHeisenbergOp`, `New.Fock.vacVector`,
  `New.Fock.fockInner`: the space, the Weil representation of U(ε), the Heisenberg action, the
  vacuum, the inner product.
* `New.Fock.polyVector`: the vector v_P(x) = P(ζ(x)) exp(−|x|²/2) of a polynomial P. It lies in the
  Fock space because derivatives of the Heisenberg action on the vacuum produce all polynomials.
* `New.Fock.polyVector_injective`: P ↦ v_P is injective.
* `New.Fock.piTensor`: the product of a family indexed by `T` (the real places), a vector on
  `T × ι`; it is compatible with polynomials and inner products.
* `New.Fock.blockU`, `New.Fock.realWeil_piTensor`: block diagonal unitary matrices act factor by
  factor.

Notions from other files:
* `New.Heisenberg`: A continuous function β on W × W, W a topological abelian group, with values of
  modulus one, multiplicative in each variable, and β(x,x) = 1.
* `New.Fock.normalizedVolume`: Lebesgue measure on `ι → ℂ` divided by `π ^ card ι`.
* `New.principalMinor`: the determinant of the block of a square matrix on the indices that
  satisfy a condition.
* `New.Heisenberg.IsVacuum.modelSubmodule`: The complex subspace of integrable functions v on W
  satisfying the reproducing identity v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y) for every x, where β is the
  bicharacter, e the vacuum and μ the measure.

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` for sources.
-/

noncomputable section

/-!
## The real Heisenberg datum and creation and annihilation operators

* `New.Fock.realHeisenberg`, `New.Fock.realVac`: the bicharacter β(x,y) = exp(i Im y*εx) on ℂ^ι and
  the Gaussian exp(−|x|²/2).
* `New.Fock.posProj`, `New.Fock.holomorphicCoord`: the projection on the coordinates of sign +1, and
  the map that conjugates these coordinates.
* `New.Fock.raiseOp`, `New.Fock.lowerOp`, `New.Fock.glOp`: the operators A_a, B_b on polynomials
  (one multiplies by the variable, the other differentiates, according to the sign) and A_a B_b.
-/

/-!
## Positive and negative projections and the real multiplier

Matrix facts for the unitary group U(ε) = `New.USign` ε of the diagonal matrix of signs ε.
P₊ = `New.Fock.posProj` ε is the projection on the positive coordinates, and P₋ = 1 − P₊ the
projection on the negative coordinates.

* `New.Fock.signMatrix_eq_posProj_sub`: the matrix of signs is P₊ − P₋.
* `New.Fock.principalMinor_sign_eq_det`: the minor on the negative indices is det(P₊ + P₋u).
* `New.Fock.norm_realMultiplier_le`: the multiplier, the conjugate of that minor, is at most
  ‖u‖^{|ι|}.
-/

/-!
## The Gaussian vacuum

* `New.Fock.beta_mul_realVac`: the translated Gaussian is the reproducing kernel `exp (ζ(y)* ζ(x))`
  times two Gaussians, where `ζ = New.Fock.holomorphicCoord ε` conjugates the positive coordinates.
* `New.Fock.integral_exp_holomorphicCoord`: the reproducing formula for exponentials, a Gaussian
  integral.
* `New.Fock.isVacuum_realVac`: the Gaussian is a vacuum, by these two formulas.
-/

namespace New.Fock

/-!
## Unitary action on the real Heisenberg datum and sums of data

* `New.Fock.realCoordSum`: a splitting of the index set splits the datum and the Gaussian.
* `New.Fock.realAction`: the unitary group U(ε) acts on the datum, with multiplier
  `New.Fock.realMultiplier` and trivial cocycle; the cocycle identity is
  `New.Fock.realMultiplier_mul_integral_eq_one`, a Gaussian integral on ℂ^ι × ℂ^ι.
-/

/-!
## Fock space and polynomial vectors

* `New.Fock.fockSpace`, `New.Fock.realWeil`, `New.Fock.realHeisenbergOp`, `New.Fock.vacVector`,
  `New.Fock.fockInner`: the Fock space, the Weil representation of U(ε) and the Heisenberg action
  on it, the vacuum, the inner product.
* `New.Fock.polyVector`, `New.Fock.polyVector_injective`: the vector v_P of a polynomial P, and
  P ↦ v_P is injective.
* `New.Fock.hasDerivAt_realHeisenbergOp`: the derivative of t ↦ `New.Fock.realHeisenbergOp`(tv)v_P
  at 0 is v_Q, where Q is `New.Fock.heisenbergDeriv` ε v P.
-/

section FockSpace

open _root_.Complex _root_.MvPolynomial _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### The Fock space and its operators -/

/-- The Weil representation of U(ε) on the Fock space 𝓕: u sends c to Δ(u) ∫ c(y) ρ(uy) e dy, where
ρ is the Heisenberg action `New.Fock.realHeisenbergOp`, e is the Gaussian and Δ is the multiplier of
`New.Fock.realAction`. -/
abbrev realWeil : USign ε →* fockSpace ε →L[ℂ] fockSpace ε := weilRep (realAction ε)

/-! ### Differentiating the Heisenberg action -/

/-! ### The polynomial vectors -/

end FockSpace

/-!
## Tensor products over coordinate splittings and real places

* `New.Fock.realBoxProd`: the product of two vectors along a splitting `ι₁ ⊕ ι₂ ≃ ι` of the
  coordinates; on polynomial vectors it multiplies the polynomials
  (`New.Fock.realBoxProd_polyVector`).
* `New.Fock.piTensor`: the product of a family of Fock vectors indexed by a finite type `T`, a
  vector on `T × ι`; `New.Fock.blockU` and `New.Fock.realWeil_piTensor`: block diagonal unitary
  matrices act on such products factor by factor.
-/

end New.Fock

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.FockDualPair
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fock space oscillator actions, joint harmonics and Fischer decomposition

This file treats polynomials in the variables of `T : New.FockDualPair`, indexed by rows `r : R` and
columns `c : C`. It defines the oscillator action `New.FockDualPair.oscRows` of `gl R` on the rows.
It also defines matched parameters and joint harmonics for the theta correspondence of
`U(ε) × U(ε')`, and proves that these notions are symmetric under `New.FockDualPair.swap`. A
Fischer-type analysis of orthogonal complements in bounded degree gives criteria for the Laplacians
to vanish.

## Main definitions and results

* `New.FockDualPair`, `New.FockDualPair.swap`: the data of the dual pair, and the data with
  `globalSign` negated and rows and columns exchanged.
* `New.FockDualPair.oscRows`: the action of `gl R` on the rows. The action of `gl C` on the columns
  is `oscRows` of `swap`, and its matrix units are given by `New.FockDualPair.swap_oscRows_E`.
* `New.FockDualPair.IsMatchedPair`, `New.IsMatch`: when the parameters `l = 2λ` and `l' = 2λ'`
  correspond.
* `New.FockDualPair.IsTermwiseHarmonic`, `New.IsJointHarmonic`: termwise harmonic polynomials, and
  joint harmonics that are highest for the lowest `K`-types `l.lowestKType` and `l'.lowestKType`.
  The signs `ε` and `ε'` are carried by the types of `l` and `l'`.
* `New.Fischer.fockLaplacian_eq_zero`, `New.Fischer.isLaplaceHarmonic_of_isKHighest`: criteria for
  the Laplacians `New.FockDualPair.fockLaplacian` to vanish.

Notions from other files:
* `New.HCParam.HasGap`: `l.HasGap h` says that the entries of `l = 2λ` are distinct and congruent to
  `n − 1` mod 2, where `n` is their number, and `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.IsKHighest`: `x` is a `K`-highest vector of weight `ν`: each `E a a` acts on it by
  `ν a`, and it is killed by the compact raising operators, the `E a b` with `ε a = ε b` and
  `l b < l a`. The second condition alone is `New.GlModule.IsCompactPrimitive`.
* `New.HCParam.lowestKType`: for a parameter `l = 2λ`, the integer vector `λ + ρ − 2ρ_c`, which is
  the highest weight of the lowest `K`-type.
* `New.fockPairing`: the bilinear form `⟨P, Q⟩ = P(∂)Q(0)` on polynomials, for which monomials are
  orthogonal and `⟨x^d, x^d⟩ = d!`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Theta.LocalCorrespondence` for sources.
-/

noncomputable section

namespace New

/-!
## Oscillator actions, matched parameters and joint harmonics

`New.Fock.glOp η a b` is `raiseOp η a * lowerOp η b`, and `New.Fock.raiseOp η a` and
`New.Fock.lowerOp η a` are `X a` and `∂ a` if `η a = 1`, and `-∂ a` and `X a` otherwise.
-/

section OscillatorDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Fock _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.GlModule

variable {R C ι : Type} [DecidableEq R] [Fintype C] [DecidableEq C] [Fintype ι]

/-! ### Dual pair data and signs of the variables -/

/-- The sign `σ * ε r * ε' c` of the variable in row `r` and column `c`, where `i = (r, c)`. -/
def pairSign (σ : ℤˣ) (ε : R → ℤˣ) (ε' : C → ℤˣ) (i : R × C) : ℤˣ := σ * ε i.1 * ε' i.2

/-- The data of a dual pair in Fock space for the signs `ε`, `ε'`: a sign `σ` (`globalSign`), two
integers `γ` (`rowShift`) and `γ'` (`columnShift`), and a bijection from `R × C` to the index set
`ι` of the variables. -/
structure FockDualPair (ε : R → ℤˣ) (ε' : C → ℤˣ) (ι : Sort*) where
  /-- The sign `σ`, a factor of the sign `σ * ε r * ε' c` of each variable. -/
  globalSign : ℤˣ
  /-- The constant `γ` added to the diagonal matrix units of the row action `oscRows`. -/
  rowShift : ℤ
  /-- The constant `γ'` added to the diagonal matrix units of the column action. -/
  columnShift : ℤ
  /-- The bijection that names the variable of row `r` and column `c`. -/
  varEquiv : R × C ≃ ι

variable [Fintype R]

variable {ε : R → ℤˣ} {ε' : C → ℤˣ} (T : FockDualPair ε ε' ι) (l : HCParam ε) (l' : HCParam ε')
  (Φ : MvPolynomial ι ℂ)

namespace FockDualPair

/-- The sign `σ * ε r * ε' c` of the variable in row `r` and column `c`. -/
abbrev varSign : R × C → ℤˣ := pairSign T.globalSign ε ε'

/-- The signs of the variables as a function on `ι`: the variable `T.varEquiv (r, c)` has the sign
`σ * ε r * ε' c`. -/
@[simp]
abbrev indexSign : ι → ℤˣ := T.varSign ∘ T.varEquiv.symm

/-! ### Vacuum weight, the row action, Laplacians and polarisation -/

/-- The integer `l r - 2γ + card C`; for `l = 2λ` it is twice the centred parameter
`λ r - γ + card C / 2`. -/
@[simp]
abbrev centredParam (r : R) : ℤ := l r - 2 * T.rowShift + Fintype.card C

end FockDualPair

end OscillatorDefs

/-!
## Swap symmetry, Laplacians and Fischer decomposition in Fock space

On polynomials `⟪P, Q⟫` is the Fischer inner product `fockPairing (conj P) Q`, for which `X i` is
adjoint to `∂_i`. For it, `New.Fischer.perpInDegree j G` is the orthogonal complement of `G` in
degree at most `j`.

* `New.Fischer.oscRows_E_eq_polarisation_sub`: the compact matrix units, expressed by polarisations
  and the vacuum weight `New.FockDualPair.vacuumWeight`.
-/

section FischerDecomposition

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.InnerProductSpace _root_.GRHReadable.New.Fock _root_.Submodule _root_.Int _root_.Finset.Int _root_.Complex _root_.ComplexOrder _root_.Pi _root_.Finset.Pi

section

variable {R C : Type} {ι : Type _} [Fintype R] [Fintype C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {T : FockDualPair (R := R) (C := C) ε ε' ι}

variable [DecidableEq R] [DecidableEq C]

namespace Fischer

/-- The inner product `⟪P, Q⟫ = fockPairing (conj P) Q` on polynomials, the Fischer inner product,
makes them a normed group. -/
scoped instance instNormedAddCommGroupMvPolynomialComplex_solutions : NormedAddCommGroup (MvPolynomial ι ℂ) :=
  Core.toNormedAddCommGroup
    (cd :=
      ⟨⟨⟨(fockPairing ℂ <| map (starRingEnd ℂ) ·)⟩,
          -- conjugate symmetry
          by simp [map_fockPairing, fockPairing_comm, map_leftInverse conj_conj _],
          -- `0 ≤ re ⟪P, P⟫`
          by
            simp
            grind [fockPairing_star_self_pos, zero_re, pos_iff],
          -- additive and conjugate linear in the first variable
          by simp, by
            simp [← C_mul']
            simp [C_mul']⟩,
        -- definite
        by grind [fockPairing_star_self_pos, inner]⟩)

scoped instance instInnerProductSpaceComplexMvPolynomial_solutions : InnerProductSpace ℂ (MvPolynomial ι ℂ) := .ofCore _

/-- For the Fischer inner product on complex polynomials, multiplication by `X b` is adjoint to the
partial derivative `pderiv b`, on either side of the inner product. -/
@[scoped simp]
theorem inner_X_mul {b : ι} {P Q : MvPolynomial ι ℂ} :
    ⟪X b * P, Q⟫_ℂ = ⟪P, pderiv b Q⟫_ℂ ∧ ⟪P, X b * Q⟫_ℂ = ⟪pderiv b P, Q⟫_ℂ := by
  simp [inner, fockPairing_mul_X, mul_comm (X b), fockPairing_comm (map _ _), pderiv_map]

/-! ### Degree filtration and vanishing of the Laplacians -/

end Fischer

end

end FischerDecomposition

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.FittingIdealsAndLengths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-! ### Relations, the functions they kill, and lengths modulo a submodule -/

variable {R B S T Z}

/-! ### Maps and monotonicity of relative lengths -/

variable [DVR O]

/-! ### Length bounds over a discrete valuation ring -/

@[simp]
lemma length_quot_span_eq_addVal : length O (QuotSpan a) = addVal O a := Ring.ord_eq_addVal a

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
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MatricesNearIdentity
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- An integral weight as a diagonal matrix. -/
@[simp] abbrev intDiagonal (w : n → ℤ) : Matrix n n ℂ := diagonal fun i ↦ (w i : ℂ)

end New.DiscreteSeries

end FrobeniusNormTools

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.CoefficientRings
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.instAlgebraAinfWittCFlat _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAlgebraPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instAlgebraWittVector_solutions _root_.GRHReadable.New.Period.instCharPResidueFieldOFlat _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteAinfSpanInsertSetSingletonXi _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgClosedCFlat _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instMulSemiringActionCFlat _root_.GRHReadable.New.Period.instPerfectRingMultiplicativeOfModuleNNRat_solutions _root_.GRHReadable.New.Period.instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf _root_.GRHReadable.New.Period.instSMulCommClassPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpOfFrobGal _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.epsPow_one _root_.GRHReadable.New.Period.frobEnd_algebraMap _root_.GRHReadable.New.Period.frobEnd_tau _root_.GRHReadable.New.Period.frobEnd_teichmuller _root_.GRHReadable.New.Period.not_p_dvd_xi _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.smul_frobEnd _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coefficient rings of ℓ-adic lattices, and length versus cardinality of modules

The coefficient rings over which ℓ-adic lattices are taken, and, for modules over an ℓ-adic
integer ring, a comparison of length with cardinality.

* `New.card_eq_pow_length`: over an ℓ-adic integer ring R with residue field k, a module of finite
  length has #k ^ length elements.
* `New.length_le_of_card_le`, `New.length_le_of_card_dvd`: an inequality of cardinalities (the
  smaller module being finite) or a divisibility of cardinalities gives an inequality of lengths.
* `New.CoeffRing ℓ`: the rings of integers O of finite Galois extensions of ℚ_ℓ inside ℚ̄_ℓ. Each is
  a finite ℤ_ℓ-module, compact, and a discrete valuation ring with divisibility read from the norm
  (`New.CoeffRing.dvd_iff_norm_le`).
* `New.CoeffRing.eventually_mem`: an element of norm at most 1 lies in all sufficiently large
  coefficient rings. That the rings are directed by inclusion is an instance.

Three imported notions occur in the statements:

* `New.ThePrime ℓ`: the class saying that ℓ is prime, which fixes the prime ℓ in scope;
* `New.DVR O`: O is an integral domain and a discrete valuation ring;
* `New.PadicIntegerRing R ℓ`: R is a discrete valuation ring of characteristic 0, finite and free
  over ℤ_ℓ, with finite quotients by nonzero ideals.
-/

-- These instances on subalgebras get priority 10, so that other instances are tried first.
open _root_.Subalgebra in
attribute [instance 10] instSMulSubtypeMem instMulActionSubtypeMem moduleLeft
  instDistribMulActionSubtypeMem instSMulWithZeroSubtypeMem instMulActionWithZeroSubtypeMem

namespace New

open _root_.PadicInt _root_.IsDiscreteValuationRing _root_.NeZero _root_.IsLocalRing _root_.Module _root_.IntermediateField _root_.minpoly _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.GRHReadable.Nat _root_.Nat

variable {R : Type*} (ℓ : ℕ) [ThePrime ℓ] {X Y : Type} [CommRing R]

/-- The coefficient rings at ℓ: the ℤ_ℓ-subalgebras of ℚ̄_ℓ that are the ring of integers of some
finite Galois extension K of ℚ_ℓ inside ℚ̄_ℓ, that is, the elements of K of norm at most 1. -/
abbrev CoeffRing : Type :=
  Set.range fun K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦
    ⟨NormedField.valuation.integer.toSubsemiring, fun r : ℤ_[ℓ] ↦
        (norm_algebraMap' (PadicAlgCl ℓ) (r : ℚ_[ℓ])).trans_le r.2⟩ ⊓
      K.toSubalgebra.restrictScalars ℤ_[ℓ]

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}

/-- A coefficient ring O is cut out by some finite Galois extension K of ℚ_ℓ: its elements are
those of K of norm at most 1. -/
lemma CoeffRing.exists_mem_iff (O : CoeffRing ℓ) :
    ∃ K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
      ∀ x : PadicAlgCl ℓ, x ∈ O.val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField := by
  obtain ⟨_, K, rfl⟩ := O
  exact ⟨K, fun x ↦ Iff.rfl⟩

/-- The elements of a coefficient ring have norm at most 1. -/
@[simp]
lemma CoeffRing.norm_le_one (x : ↑O) : ‖x.val‖ ≤ 1 :=
  (CoeffRing.exists_mem_iff O).elim fun _ hK ↦ ((hK x.val).mp x.prop).1

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.KummerChartExistence
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.OFlat end GRHReadable.New.Period.OFlat
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Witt coefficients, the Frobenius group action and existence of Kummer charts

Let Λ = `New.Lift.WittFq f` be the ring of Witt vectors of the field with p^f elements inside O^♭,
with p implicit, and let θ be Fontaine's map from A_inf to O_C. The group ℤ × Γ acts on O^♭, A_inf
and W(C^♭), where (n, g) acts as φ^n j(g) and φ is the bijective Frobenius. A local field is given
by `Γ : GroupOverGp p`, a group with a homomorphism j = `toGp` to `Gp p` of open image; the field is
the subfield of ℚ̄_p fixed by the image. Every such field has a Kummer chart: a chart
S = Λ⟦z⟧ ⊂ A_inf with a subgroup Γ' of Γ of index prime to p, such that j(Γ') fixes Λ and θ(z) and
moves z to every [ε]^l z.

## Main definitions and results

* `New.Lift.wittToQpBar`: the restriction of θ to Λ, with values in the algebraic closure of
  `ℚ_[p]`; it is injective (`New.Lift.wittToQpBar_injective`).
* `New.Lift.FrobGroup`: the group ℤ × Γ, with Frobenius `New.Lift.FrobGroup.φ`.
* `New.Lift.KummerChart`: a Kummer chart; `New.Lift.KummerChart.IsUnramified`: it is unramified.
* `New.Lift.exists_kummerChart`: every such field has a Kummer chart, with ef the degree of the
  field.

Notions from other files:
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring
  of integers of C_p.
* `New.Lift.Chart`: A Λ-algebra map Λ[[X]] → A_inf with image S, sending X to a non-unit Teichmüller
  lift z and a series X^e A + p, A a unit, to an element E that generates ker θ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` and `Lib.PadicHodge.PeriodRings.DeRhamPeriods`
for sources.
-/

noncomputable section

namespace New.Lift

/-! ## Embedding the Witt coefficients in ℚ̄_p by θ -/

/-! ## Frobenius and Galois actions, and Teichmüller roots of unity -/

section FrobeniusGroup

open _root_.GRHReadable.New.Period _root_.WittVector _root_.MulSemiringAction _root_.HasEnoughRootsOfUnity _root_.GRHReadable.New.Period.OFlat

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {f : ℕ+}

/-! ### The action of ℤ × Γ -/

/-- The group ℤ × Γ (ℤ written multiplicatively); on rings with bijective Frobenius φ, such as
A_inf, the pair (n, g) acts as φ^n j(g). -/
def FrobGroup (Γ : GroupOverGp p) : Type := Multiplicative ℤ × Γ
  deriving Group

/-- The projection ℤ × Γ → Γ. -/
def FrobGroup.snd : FrobGroup Γ →* Γ := MonoidHom.snd (Multiplicative ℤ) Γ

/-- The element (1, identity) of ℤ × Γ, which acts on O^♭, A_inf and W(C^♭) as the Frobenius φ. -/
def FrobGroup.φ : FrobGroup Γ := (Multiplicative.ofAdd 1, 1)

/-- The inclusion Γ → ℤ × Γ, g ↦ (0, g). -/
def FrobGroup.inr : Γ →* FrobGroup Γ := MonoidHom.inr (Multiplicative ℤ) Γ

instance instMulSemiringActionFrobGroupOFlat : MulSemiringAction (FrobGroup Γ) OFlat :=
  -- `(n, g)` acts by the `n`-th power of Frobenius composed with `toGp g`; these two commute.
  .compHom OFlat <|
    (zpowersHom _ (frobeniusEquiv OFlat p)).noncommCoprod ((toRingAut (Gp p) OFlat).comp toGp)
      fun n g ↦ Commute.zpow_left (RingEquiv.ext fun x ↦ by simp [frobenius_def]) _

/-- The element φ = (1, 1) of ℤ × Γ acts on O^♭ as the Frobenius x ↦ x^p. -/
lemma phi_smul_oFlat (x : OFlat) : FrobGroup.φ • x = frobEnd x := by
  -- by definition `FrobGroup.φ • x` is `(1 • x) ^ p`
  change ((1 : FrobGroup Γ) • x) ^ p = frobEnd x
  rw [one_smul, frobEnd_apply]

lemma phi_smul_ainf (x : Ainf) : FrobGroup.φ • x = frobEnd x :=
  ext fun (n : ℕ) ↦ phi_smul_oFlat (x.coeff n)

/-! ### Teichmüller roots of unity -/

end FrobeniusGroup

/-!
## Existence of Kummer charts

Here z = [u] is the Teichmüller lift of some u in O^♭, and `epsTilt` is ε = (1, ζ_p, ζ_{p²}, …).

* `New.Lift.exists_smul_teichmuller_eq`: the compactness step from roots of π to compatible towers
  of roots.
-/

section KummerChartExists

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.OFlat _root_.GRHReadable.New.Variety _root_.PadicComplex _root_.NeZero _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.GRHReadable.New.Selmer _root_.IsLocalRing _root_.PreTilt

attribute [local instance low] Fintype.ofFinite

variable {p : outParam ℕ} [ThePrime p] (Γ : outParam (GroupOverGp p))

/-- The map `thetaPhiInv a` = θ ∘ φ^{−a} sends φ^a • r to θ(r), for r in A_inf and φ = (1, 1). -/
@[simp]
lemma KummerChart.thetaPhiInv_phi_pow [GroupOverGp p] (a : ℕ) (r : Ainf) :
    thetaPhiInv a (FrobGroup.φ ^ a • r) = theta r := by
  induction a with
  | zero => simp [thetaPhiInv]
  | succ a ih => simp [pow_succ', mul_smul, phi_smul_ainf, ih]

end KummerChartExists

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.ArtinSchreierSequence
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# W(𝔪^♭), the diagonal tensor module W(C^♭) ⊗ T and the Artin–Schreier sequence

`New.Period.OFlat = O^♭` is the tilt of the ring of integers of `ℂ_p`, and `New.Period.CFlat = C^♭`
is its fraction field. We write `New.Period.WittCFlat = W(C^♭)` and `A_inf = W(O^♭)`; the prime is
fixed by `[ThePrime p]`, and `New.Gp p` is the Galois group of `ℚ̄_p` over `ℚ_p`. The ideal
`W(𝔪) = W(𝔪^♭)` of `A_inf` is introduced, and the sets `W(𝔪) + p ^ m W(C^♭)` serve as neighbourhoods
of `0` for which the Galois action on `W(C^♭)` is continuous. For a group Γ (`[GroupOverGp p]`,
elements of type `GroupOverGp.G`) that maps to `Gp p`, and a representation of Γ on a ℤ_p-module T,
the module W(C^♭) ⊗ T with the diagonal action of ℤ × Γ is built, together with base change of
linear and bilinear maps. For T = ℤ_p/p^m(1) this gives an Artin–Schreier sequence: φ − 1 is onto,
and its kernel modulo W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.

## Main definitions and results

* `New.Lift.wittOfMaxIdeal`: the kernel of the reduction `A_inf → W(k)`; by
  `New.Lift.mem_wittOfMaxIdeal` its elements are the Witt vectors none of whose coefficients is a
  unit.
* `New.Lift.WittCFlat.eventually_smul_sub_mem`: for `a`, `d` in `W(C^♭)` and `g` near `1` in
  `New.Gp p`, the element `(g • a - a) * d` lies in `W(𝔪) + p ^ m W(C^♭)`.
* `New.Lift.DiagTensor`: the module W(C^♭) ⊗ T with its diagonal action.
* `New.Lift.smallPart`: the A_inf-submodule W(𝔪^♭)·(1 ⊗ 1) of M = W(C^♭) ⊗ ℤ_p/p^m(1).
* `New.Lift.TateTwist.exists_eq_phi_smul_sub`,
  `New.Lift.TateTwist.exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem` and
  `New.Lift.TateTwist.eq_zero_of_mk_one_mem_smallPart`: φ − 1 is onto M, and its kernel modulo
  W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.
* `New.Lift.TateTwist.eventually_map_smul_sub_mem_smallPart`: let ρ be a representation with
  ρ(g)y − y divisible by p^m for g near 1, and let L be a linear map from W(C^♭) ⊗ ρ into M. Then
  for each v, L(gv − v) lies in W(𝔪^♭)·(1 ⊗ 1) for g near 1.

Notions from other files:
* `New.Period.toWittResidue`: the ring map `A_inf = W(O^♭) → W(k)`, `k` the residue field of `O^♭`,
  that reduces each Witt coordinate.
* `New.Lift.FrobGroup Γ`: the group `ℤ × Γ`; `FrobGroup.snd` is the projection to `Γ`, `inr g` is
  `(0, g)` and `φ` is `(1, 1)`, which acts as the Frobenius.
* `New.Period.nearOne Γ`: the filter "near `1`" on `Γ`, pulled back from the neighbourhoods of `1`
  in `Gp p`.

## Relation to the literature

Known result: The Artin–Schreier–Witt resolution over the tilt. Only the φ−1 step of Herr's complex
is treated, on Witt vectors of the tilt of C_p modulo p^m, and the Γ-step is not treated. Source: L.
Herr, Sur la cohomologie galoisienne des corps p-adiques, Bull. SMF 126 (1998) 563–600.
-/

noncomputable section

/-! ## The ideal W(𝔪^♭) and continuity of the Galois action on W(C^♭) -/

/-!
## The module W(C^♭) ⊗ T with its diagonal action

Let ρ be a representation of Γ on a ℤ_p-module T. `New.Lift.DiagTensor` ρ is W(C^♭) ⊗ T over ℤ_p,
with the action of ℤ × Γ (`New.Lift.FrobGroup`) given by m(a ⊗ t) = ma ⊗ ρ(m₂)t, where m₂ is the
image of m in Γ.
-/

section DiagonalTensor

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New _root_.GRHReadable.New.Period

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {ρ ρ' ρ'' : Rep ℤ_[p] Γ} (f : ρ →ₗ[ℤ_[p]] ρ') (b : ρ →ₗ[ℤ_[p]] ρ' →ₗ[ℤ_[p]] ρ'')
  {R R' : Type*} [Semiring R] [Module R WittCFlat] [SMulCommClass ℤ_[p] R WittCFlat] [Semiring R']
  [Module R' WittCFlat] [SMulCommClass ℤ_[p] R' WittCFlat] [SMul R R']
  [IsScalarTower R R' WittCFlat]

/-- The tensor product `W(C^♭) ⊗ T` over `ℤ_p`, for a representation `T` of `Γ`. -/
def New.Lift.DiagTensor (T : Rep ℤ_[p] Γ) : Type _ := WittCFlat ⊗[ℤ_[p]] T
  deriving AddCommGroup

namespace New.Lift.DiagTensor

instance instModule : Module R (DiagTensor ρ) := leftModule

deriving instance IsScalarTower R R' for DiagTensor ρ

instance instDistribMulActionFrobGroup : DistribMulAction (FrobGroup Γ) (DiagTensor ρ) :=
  .compHom (WittCFlat ⊗[ℤ_[p]] ρ)
    ((actionRep ℤ_[p] WittCFlat (.id (FrobGroup Γ))).tprod (ρ.ρ.comp FrobGroup.snd))

/-- For a `ℤ_p`-linear map `f : T → T'`, the `W(C^♭)`-linear map `1 ⊗ f` from `W(C^♭) ⊗ T` to
`W(C^♭) ⊗ T'`. -/
def map : DiagTensor ρ →ₗ[WittCFlat] DiagTensor ρ' := f.baseChange WittCFlat

/-- For a `ℤ_p`-bilinear map `b : T × T' → T''`, its `W(C^♭)`-bilinear extension
`(W(C^♭) ⊗ T) × (W(C^♭) ⊗ T') → W(C^♭) ⊗ T''`. -/
def pair : DiagTensor ρ →ₗ[WittCFlat] DiagTensor ρ' →ₗ[WittCFlat] DiagTensor ρ'' :=
  baseChangePairing b

/-- The map `(a, t) ↦ a ⊗ t` into `W(C^♭) ⊗ T`, linear over `W(C^♭)` in `a` and over `ℤ_p` in
`t`. -/
def mk : WittCFlat →ₗ[WittCFlat] ρ →ₗ[ℤ_[p]] DiagTensor ρ :=
  AlgebraTensorModule.mk ℤ_[p] WittCFlat WittCFlat ρ

/-- A property of the elements of `W(C^♭) ⊗ T` that holds for the pure tensors `a ⊗ t` and is
stable under addition holds for all elements. -/
@[elab_as_elim]
protected lemma induction {P : DiagTensor ρ → Prop} (x : DiagTensor ρ)
    (h_mk : ∀ (a : WittCFlat) (t : ρ), P (mk a t))
    (h_add : ∀ x y : DiagTensor ρ, P x → P y → P (x + y)) : P x :=
  TensorProduct.inductionOn (motive := P) x h_mk h_add

@[simp]
lemma smul_mk (m : FrobGroup Γ) (a : WittCFlat) (t : ρ) :
    m • no_index (mk a t) = mk (m • a) (ρ.ρ (FrobGroup.snd m) t) :=
  rfl

@[simp]
lemma map_mk (a : WittCFlat) (t : ρ) : map f (no_index (mk a t)) = mk a (f t) := rfl

@[simp]
lemma pair_mk (a a' : WittCFlat) (t : ρ) (t' : ρ') :
    pair b (no_index (mk a t)) (no_index (mk a' t')) = mk (a * a') (b t t') :=
  rfl

end New.Lift.DiagTensor

end DiagonalTensor

/-!
## The Artin–Schreier sequence with coefficients ℤ/p^m(1)

Let M be W(C^♭) ⊗ ℤ_p/p^m(1): the module `New.Lift.DiagTensor` of the representation of Γ on ℤ_p/p^m
through the cyclotomic character `New.Period.χ`. In Lean this is
`Rep.of (charRep (QuotSpan (p ^ m)) χ)`, where `QuotSpan` is ℤ_p modulo the span of p^m and
`charRep` makes Γ act through χ.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.Ideal.Quotient _root_.GRHReadable.New.Lift.FrobGroup _root_.algebraMap _root_.WittVector _root_.Witt _root_.GRHReadable.New.Period.Witt

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]

@[simp]
lemma FrobGroup.snd_inr (g : GroupOverGp.G) : snd (FrobGroup.inr g) = g := rfl

@[simp]
lemma FrobGroup.snd_phi : snd φ = 1 := rfl

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.PeriodCoefficients
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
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

section TiltProducts

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.GRHReadable.New.Variety.PadicTest _root_.Perfection _root_.Equiv _root_.GRHReadable.Function _root_.Function

/-- If `x ↦ (f x, g x)` is bijective for linear maps `f : X ⟶ Y` and `g : X ⟶ Z`, then so is
`x ↦ (U.map f x, U.map g x)` for every functor `U` from modules to types that preserves finite
products. -/
lemma _root_.GRHReadable.Function.Bijective.map_prod {S : Type*} [Ring S] {X Y Z : ModuleCat S} {f : X ⟶ Y}
    {g : X ⟶ Z} (hfg : Bijective fun x : X ↦ (f x, g x)) (U : ModuleCat S ⥤ Type*)
    [PreservesFiniteProducts U] :
    Bijective fun x : U.obj X ↦ (U.map f x, U.map g x) := by
  -- `X` with `f` and `g` is a product of `Y` and `Z`, so its image under `U` is a product of types.
  have h_iso : IsIso ((Y.binaryProductLimitCone Z).isLimit.lift (BinaryFan.mk f g)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hfg
  have h_prod : IsLimit (BinaryFan.mk f g) := (Y.binaryProductLimitCone Z).isLimit.ofPointIso
  exact ((mapIsLimitOfPreservesOfIsLimit U _ _ h_prod).conePointUniqueUpToIso
    (Types.binaryProductLimit (U.obj Y) (U.obj Z))).toEquiv.bijective

end TiltProducts

/-!
## Period ring pairs and additivity of period coefficients

Let `S` be an `A_inf`-algebra and `K` an `S`-algebra. The period coefficient sends a `p`-adic test
with ring `R` to `K ⊗ (S ⊗ W(R♭))^`, where `^` is `p`-adic completion. `Ψ` is any functor
isomorphic to it.
-/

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
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.HodgeTateJumps
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hodge frames and Hodge–Tate jumps under operations on representations

This file works with the period ring B_dR⁺, its uniformiser `t` and its residue map θ to ℂ_p. An
invertible matrix `U` of de Rham periods with `N g · g U = U` for `g` near 1 is brought into the
form `New.Period.hodgeMatrix W k` by an algebraic change of basis, and the columns of θ(W) are then
Hodge–Tate vectors. From this the file builds Hodge–Tate frames of potentially crystalline
representations, counts their jumps, and computes the jumps under base change, restriction of
scalars, twists, duals and submodules of products.

## Main definitions and results

* `New.Period.exists_isHodgeFrame`: an invertible `U` over B_dR with `N g · g U = U` becomes
  `hodgeMatrix W k`, with `W` invertible over B_dR⁺, after an algebraic change of basis of
  determinant 1.
* `New.Period.IsPotentiallyCrystalline.exists_isHodgeTateFrame`: there is an invertible `P` over
  `ℂ_[p]` whose columns are Hodge–Tate vectors of weights `k` (`New.Period.IsHodgeTateFrame`); the
  `k i` are the jumps, and the rows of `P⁻¹` form a basis of Hodge–Tate maps
  (`New.Period.hodgeTateMaps`).
* `New.Period.IsPotentiallyCrystalline.exists_hasJumps`: the number of jumps is the rank.
* `New.Period.jump_baseChange`, `New.Period.IsPotentiallyCrystalline.sum_jump_eq_jump_overZp`:
  extension, restriction of scalars.
* `New.Period.jump_twist_of_period`, `New.Period.jump_twist_cyclotomicGp`,
  `New.Period.hasJumps_of_cyclotomicGp_zpow`: twists shift jumps.
* `New.Period.exists_jump_of_jointly_injective`: a jump of a submodule of ∏ S_i is a jump of some
  S_i.

Notions from other files:
* `New.Period.BdRPlus`, `New.Period.BdR` (built for the prime p fixed by the instance `ThePrime p`,
  hence written without `p`): the discrete valuation ring B_dR⁺, with uniformiser `t`
  (`New.Period.tPeriod`) and residue map θ to ℂ_p (`New.Period.thetaBdR`), and its fraction field
  B_dR.
* `New.cyclotomicGp`: The p-adic cyclotomic character χ of G_p = Gal(Q̄_p over Q_p) (`New.Gp`);
  `New.Period.χ` is its composite with `toGp : Γ → G_p`, the map supplied by the class `OverGp Γ p`;
  the "open image" of `toGp` assumed in the lemmas comes with this class.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along `toGp` of the filter of
  neighbourhoods of the identity.
* `New.Period.IsPotentiallyCrystalline`: ρ is potentially crystalline: the vectors of Bmax ⊗ T (Bmax
  the crystalline period ring B_max, a ℤ_p-algebra on which G_p acts) fixed by `toGp g ⊗ ρ g` for
  `g` near 1 span Bmax ⊗ T.
* `New.Period.hodgeTateMaps`, `New.Period.jump`: the space of γ-semilinear forms f on T with f(g
  x) = χ(g)^(−u) · g f(x) for g near 1, and its dimension, the multiplicity of the jump u.
* `New.Period.overZp`: A representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.HasJumps`: The property of a multiset J of integers that for every integer u the
  multiplicity of the jump u of T at γ equals its count in J.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

noncomputable section

namespace New.Period

/-!
## The Hodge frame of a Galois-invariant matrix of de Rham periods

`New.Period.BdRPlus` is the discrete valuation ring B_dR⁺ with uniformiser `t`
(`New.Period.tPeriod`; `New.Period.tUnit` as a unit of the field B_dR) and residue map
`New.Period.thetaBdR` to ℂ_p. Galois acts on `t` by the cyclotomic character.

* `New.Period.hodgeMatrix W k`: the matrix `W · diag (t ^ k i)`.

Group elements are `toGp g` with `g` along a filter `F` coarser than `New.Period.nearOne Γ`.
-/

section HodgeFrame

open _root_.GRHReadable.Matrix _root_.Matrix _root_.nonZeroDivisors _root_.GRHReadable.New.Period.BdRPlus _root_.IsDiscreteValuationRing _root_.IsScalarTower _root_.GRHReadable.Finset _root_.Finset _root_.RingHom _root_.GRHReadable.Function _root_.Function _root_.Units _root_.Filter _root_.algebraMap

variable {p : ℕ} [ThePrime p] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
  [Algebra A (PadicAlgCl p)] [Algebra A BdR] [IsScalarTower A (PadicAlgCl p) BdR]

/-- Cramer's rule for one column: if `W *ᵥ a = c • V` and `a i = 1`, then `det W = c * det W'`,
where `W'` is `W` with the column `i` replaced by `V`. -/
lemma _root_.GRHReadable.Matrix.det_eq_mul_det_updateCol_of_mulVec_eq_smul_of_apply_eq_one {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] {W : Matrix n n R} {a V : n → R} {c : R} {i : n}
    (h_mulVec : W *ᵥ a = c • V) (h_one : a i = 1) :
    W.det = c * (W.updateCol i V).det := by
  have h_cramer : cramer W (W *ᵥ a) = W.det • a := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  calc W.det = cramer W (W *ᵥ a) i := by
        rw [h_cramer, Pi.smul_apply, h_one, _root_.smul_eq_mul, mul_one]
    _ = c * (W.updateCol i V).det := by
      rw [h_mulVec, map_smul, Pi.smul_apply, cramer_apply, _root_.smul_eq_mul]

end HodgeFrame

/-!
## Hodge–Tate frames and jumps of potentially crystalline modules

For `ρ` potentially crystalline (`New.Period.IsPotentiallyCrystalline`) on a free `R`-module with
basis `e`, with `R` algebraic over `ℤ_[p]` and `toGp` of open image, the Hodge–Tate decomposition is
written in matrices.

The frame is the image under θ (`New.Period.thetaBdR`) of a basis adapted to the Hodge filtration
(`New.Period.exists_isHodgeFrame`).
-/

/-!
## Hodge–Tate jumps under operations on representations

Here Γ maps to G_p by `toGp`, with open image, and acts on an R-module T; γ : R → ℂ_p is a
ℤ_p-algebra map. `New.Period.hodgeTateMaps ρ γ u` is the Q̄_p-space of γ-semilinear forms f on T
with f(g x) = χ(g)^(−u) · g f(x) for g near 1 (`New.Period.nearOne`), and `New.Period.jump ρ γ u`,
its dimension, is the multiplicity of the jump u; so χ^c has the jump −c.

* `New.Period.jump_baseChange`, `New.Period.jump_twist_of_period`: extension of scalars, twists.
* `New.Period.exists_jump_bound`: the jumps at γ are bounded.
* `New.Period.jump_eq_of_pairing`: duals.
-/

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.FiniteCocycle
attribute [-instance] _root_.GRHReadable.New.Fock.isVacuum_realVac _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU
attribute [-simp] _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.piTensor_apply _root_.GRHReadable.New.Fock.polyVector_apply _root_.GRHReadable.New.Fock.polyVector_injective _root_.GRHReadable.New.Fock.polyVector_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The finite cocycle as a finite Gauss sum, and its triviality

This file treats the matrix action of the finite unitary group `New.Gf` on the finite Heisenberg
datum `New.stdLattice.finHeisenberg` of vectors `ι → 𝔸f E`, with vacuum `New.stdLattice.finVac` and
multiplier `New.finMultiplier`. We write `Ô` for `New.Ô E`, `ψ₀` for
`New.stdLattice.selfDualAddChar E`, `x* y` for `star x ⬝ᵥ y`, and `c₀` for `WeilData.traceOne`.
The double integral in the resulting cocycle is a finite Gauss sum, and the cocycle equals `1`.

## Main definitions and results

* `New.stdLattice.exists_gauss_sum_finProjAction`: the double integral in the cocycle is a Gauss sum
  over a finite module over `New.Ô`, the ring of integral finite adeles.
* `New.stdLattice.mem_cocycleRadical`: the cocycle is `1` at all `g` and `s`.
* `New.finAction`: the same action with cocycle `1`, as used for the adelic Weil representation.

Notions from other files:
* `New.WeilData`: Weil data on a CM field E: ȷ in E with ȷ = −ȷ̄, a finite idele α for which Ô is
  self-dual under (z, u) ↦ ψ_f(ȷαᾱzu), and a splitting character υ.
* `New.Heisenberg.IsVacuum`: a vacuum for β and μ is a continuous, integrable, even, real function e
  with e(0) = 1 and ∫ e(z)e(x−y−z)β(z,y)β(z+y,x) dμ(z) = e(y)e(x).
* `New.Heisenberg.MultiplierAction`: an action of G on W that preserves β and μ. It comes with a
  continuous multiplier Δ: G → ℂ such that Δ(1) = 1, Δ(g⁻¹) = conj Δ(g) and Δ(g)Δ(h)Δ((gh)⁻¹) ∬
  e(hx)e(ghy)β(x,y)e(x+y) = c(g,h).
* `New.stdLattice.finVac`: the function `ψ₀ (c₀ x* x / 2)` on the lattice `Ô ^ ι` and `0` off it.
* `New.finMultiplier`: for g in `New.Gf`, Δ_f(g) = χ_f(det u) with uÔ^ι = Ô^ι ∩ g⁻¹Ô^ι and
  χ_f = υ|·|^(−1/2).

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

namespace New.stdLattice

/-!
## The finite cocycle as a finite Gauss sum

The vacuum `New.stdLattice.finVac` vanishes off the standard lattice. So the integrand of the double
integral that defines the cocycle lives on a compact module, where it is invariant under an open
submodule.
-/

/-!
## Triviality of the finite cocycle

* `New.stdLattice.finProjAction_cocycle_eq_one_of_mem`: the cocycle at `(g, s)` is `1` when `s` lies
  in the stabiliser `New.stdLevel` of the standard lattice.

The `s` at which the cocycle is `1` for all `g` form a subgroup,
`New.Heisenberg.IsVacuum.cocycleRadical`. It contains `New.stdLevel`, so only `s` supported on one
pair of conjugate places remain. The cocycle has absolute value `1`, and
`New.stdLattice.exists_gauss_sum_finProjAction` turns it into a Gauss sum. At a split place `w`,
where one may assume `s⁻¹` integral at `w`, all terms of this sum are `1`. At a place fixed by
conjugation `New.eq_one_of_apply_apply_eq_neg` fixes the sign.
-/

section FiniteCocycleTrivial

open _root_.Complex _root_.NumberField _root_.GRHReadable.New.Gf _root_.ComplexOrder _root_.GRHReadable.New.WeilData _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.New.Weil _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E ι : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [WeilData E]

/-- The finite cocycle has absolute value one, as the operators of the action are isometries. -/
lemma norm_cocycle_eq_one (g s : Gf E ι) : ‖finProjAction.1 g s‖ = 1 := by
  -- The product of the operators of `(g * s)⁻¹`, `g` and `s` is the scalar `finProjAction.1 g s`
  -- (`weilOp_inv_mul_weilOp_mul_weilOp`), and each preserves `modelInner`; apply it to the vacuum,
  -- a unit vector.
  let A := (finProjAction (E := E) (ι := ι)).2
  let v : Model (finHeisenberg E ι) := isVacuum_finVac.vacElem
  have h_isometry (x : Gf E ι) (f : Model (finHeisenberg E ι)) :
      modelInner (weilOp A x f) (weilOp A x f) = modelInner f f :=
    modelInner_weilOp A x f f (finProjAction_cocycle_eq_one_of_mem (one_mem _) x)
  have h_triple :
      weilOp A (g * s)⁻¹ (weilOp A g (weilOp A s v)) = finProjAction.1 g s • v :=
    DFunLike.congr_fun (weilOp_inv_mul_weilOp_mul_weilOp A g s) v
  have h_unit : modelInner v v = 1 := (modelInner_vacElem ..).trans isVacuum_finVac.apply_zero
  have h_inner : modelInner (finProjAction.1 g s • v) (finProjAction.1 g s • v) = 1 := by
    rw [← h_triple, h_isometry, h_isometry, h_isometry, h_unit]
  have h_sq : ((‖finProjAction.1 g s‖ : ℝ) : ℂ) ^ 2 = 1 := by
    simpa [h_unit, ← Complex.mul_conj', mul_comm] using h_inner
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (mod_cast h_sq)

/-- **The finite cocycle is trivial**: `finProjAction.1 g s = 1` for all `g`, `s` in the finite
unitary group. It is stated as membership of `s` in `New.Heisenberg.IsVacuum.cocycleRadical` for the
action `New.stdLattice.finProjAction`, the subgroup of the `s` with `finProjAction.1 g s = 1` for
every `g`, so that the proof may argue on generators. Forming that subgroup needs
`finProjAction.1 g 1 = 1` for all `g`. This follows from
`New.stdLattice.finProjAction_cocycle_eq_one_of_mem`, since `1` lies in `New.stdLevel`.

A special case of the splitting of the Weil representation over unitary groups (Kudla) at the finite
places, for one explicit normalisation on the finite vacuum. -/
lemma mem_cocycleRadical ⦃s : Gf E ι⦄ :
    s ∈ cocycleRadical finProjAction.2 (finProjAction_cocycle_eq_one_of_mem (by simp)) := by
  -- A subgroup that contains `stdLevel E ι` and, for every `w`, the elements supported on `w` and
  -- `star w` is the whole group. For such `s` the cocycle has absolute value `1`, and its phase
  -- is read off the Gauss sum `exists_gauss_sum_finProjAction`.
  refine s.mem_of_stdLevel_le_of_supportedOn_le finProjAction_cocycle_eq_one_of_mem fun w s hs ↦ ?_
  -- At a split place we may assume `s⁻¹` integral at `w`: with `u` and `s⁻¹ u` integral at `w` and
  -- `b = ofSplitPlace hw u⁻¹`, both `b` and `b * s` are of this kind.
  wlog! h_int : w.IsSplit → (s⁻¹.atPlace w).1 ∈ (LocInt w).matrix generalizing s with h_gen
  · obtain ⟨hw, -⟩ := h_int
    obtain ⟨u, hu, hsu, -⟩ : ∃ u : GL ι (LocField w),
        IsSaturating (LocInt w).matrix (s⁻¹.atPlace w) u :=
      ⟨_, (saturatingElem s⁻¹.val).property.map_evalAt w⟩
    have hb : ofSplitPlace hw u⁻¹ ∈ supportedOn ι {w} := ofSplitPlace_mem_supportedOn hw u⁻¹
    exact (mul_mem_cancel_left (h_gen _ hb fun _ ↦ by simpa [hw] using hu)).1
      (h_gen _ (mul_mem hb hs) fun _ ↦ by simpa [hw] using hsu)
  intro g
  obtain ⟨Q, _, γ, h_sum, h_smul⟩ := exists_gauss_sum_finProjAction g s
  -- Write `g = a * b` with `a` on `w`, `star w` and `b` off them; the factor `finMultiplier b`
  -- cancels.
  obtain ⟨a, ha, b, hb, rfl, -⟩ := g.exists_supportedOn_mul_trivialOn {w}
  have h_mul (x : Gf E ι) (hx : x ∈ supportedOn ι {w}) :
      finMultiplier (x * b) = finMultiplier x * finMultiplier b :=
    glMultiplier_mul_of_map_evalAt_eq_one (atPlace_eq_one_or hx hb)
  replace h_sum : finProjAction.1 (a * b) s * finMultiplier s⁻¹ * finMultiplier (a * s) =
      (∑ q : Q, selfDualAddChar E (γ q)) * finMultiplier a := by
    simpa [← (commute_supportedOn_trivialOn hs hb).right_comm, h_mul, ha, hs, mul_mem, field,
      finMultiplier_ne_zero] using h_sum
  -- `Q` lives at `star w`: `s⁻¹` is integral at all other places, so their idempotent kills `Q`.
  let t : Ô E := ⟨idem (star {w})ᶜ, idem_mem_Ô _⟩
  have h_kill (q : Q) : t • q = 0 := by
    refine (h_smul t q).2 fun i j ↦ idem_mul_mem_Ô.2 fun u hu ↦ ?_
    suffices h_entries : (s⁻¹.atPlace u).1 ∈ (LocInt u).matrix from h_entries i j
    obtain rfl | huw := eq_or_ne u w
    · exact h_int (by simpa using hu)
    · simp [mem_supportedOn.1 hs _ huw hu]
  by_cases! hw : w.IsSplit
  · -- Split place: `1 - t` acts as the identity and has norm `0`, so every term of the sum is `1`.
    have h_idem : (1 - star t.1) * (1 - t) = 0 := by
      ext1 u
      by_cases hu : u = w <;> simp [t, star_idem, hu, hw]
    have h_one (q : Q) : selfDualAddChar E (γ q) = 1 := by
      simpa [sub_smul, h_kill, h_idem] using (h_smul (1 - t) q).1
    -- The phases of `finMultiplier a` and of `finMultiplier s⁻¹ * finMultiplier (a * s)` cancel.
    have h_quot : finProjAction.1 (a * b) s =
        Fintype.card Q * (finMultiplier a / finMultiplier (a * s) / finMultiplier s⁻¹) := by
      simpa [h_one, field, finMultiplier_ne_zero, mul_right_comm] using h_sum
    have h_nonneg : 0 ≤ finProjAction.1 (a * b) s :=
      (mul_nonneg (Nat.cast_nonneg _) (finMultiplier_div_nonneg_of_isSplit hw ha hs)).trans_eq
        h_quot.symm
    exact (eq_coe_norm_of_nonneg h_nonneg).trans (mod_cast norm_cocycle_eq_one (a * b) s)
  -- Inert place: `w.q = r ^ 2` with `-r ≡ 1` modulo `4`, and the multipliers are powers of `-r`.
  obtain ⟨r, hr_sq, hr_mod⟩ := HasPrimitiveRoot5040.exists_sq_eq_q_of_inert (w := w) hw
  obtain ⟨k₁, hk₁⟩ := exists_finMultiplier_eq_neg_pow hw hr_sq (inv_mem hs)
  obtain ⟨k₂, hk₂⟩ := exists_finMultiplier_eq_neg_pow hw hr_sq (mul_mem ha hs)
  obtain ⟨m, hm⟩ := exists_finMultiplier_eq_neg_pow hw hr_sq ha
  rw [hk₁, hk₂, hm, mul_assoc, ← pow_add] at h_sum
  exact eq_one_of_gauss_sum_of_inert hw (fun t q ↦ (h_smul t q).1) h_kill hr_sq hr_mod
    (norm_cocycle_eq_one (a * b) s) h_sum

/-- The matrix action of the finite adelic unitary group on the finite Heisenberg datum with
multiplier `New.finMultiplier`, together with the fact that its cocycle is identically 1. -/
def _root_.GRHReadable.New.finAction : (finHeisenberg E ι).MultiplierAction (latticeMeasure E ι) finVac
  (Gf E ι) :=
  { finProjAction.2 with cocycle g _ := mem_cocycleRadical g }

end FiniteCocycleTrivial

end New.stdLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.AdelicRepresentation
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU
attribute [-simp] _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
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

namespace New

/-! ## The adelic Heisenberg datum as sum of its real and finite parts -/

/-!
## Multiplier, vacuum measure and action of the adelic unitary group

* `New.weilMultiplier`: the multiplier `Δ`, the product of the real ones `New.Fock.realMultiplier`
  and the finite one `New.finMultiplier`.
* `New.vacuumMeasure`, `New.isVacuum_vacuumFn`: a Haar measure on `𝔸 ^ n` for which
  `New.vacuumFn` is a vacuum.
* `New.adelicAction`: the action of `New.G E s` by matrices, with multiplier `Δ`.
-/

section AdelicAction

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.U _root_.NumberField _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.G

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (g : G E s)

/-- The multiplier Δ(g) = Δ_f(g_f) ∏_w conj(det d_w) of an element g of the adelic unitary group
`G E s`: the product runs over the infinite places w, d_w is the block of g_w on the coordinates of
sign −1, and Δ_f is `New.finMultiplier`, the multiplier of the action `finAction` on finite adelic
vectors. -/
def weilMultiplier : ℂ := (∏ w : InfinitePlace E, realMultiplier (g.1 w)) * finMultiplier g.2

set_option synthInstance.maxSize 999

/-- The Haar measure on 𝔸^n that is the image of the product of `New.Fock.normalizedVolume` and
`New.latticeMeasure` under the isomorphism `New.adelicSum` from real and finite coordinates. The
isomorphism does not depend on the signs, so the signs `1` are used. -/
def vacuumMeasure : Measure (n → 𝔸 E) :=
  ((normalizedVolume (InfinitePlace E × n)).prod (latticeMeasure E n)).map (adelicSum E 1).equiv
  deriving IsAddHaarMeasure

/-- The function `New.vacuumFn` (Gaussian at infinity times twisted lattice indicator at finite
places) is a vacuum, in the sense of `New.Heisenberg.IsVacuum`, for the bicharacter β of signs s and
the measure `New.vacuumMeasure`: it is the product of a real and a finite vacuum. -/
instance isVacuum_vacuumFn : (adelicHeisenberg E s).IsVacuum vacuumMeasure vacuumFn :=
  (adelicSum E s).isVacuum

/-- The continuous, β- and measure-preserving action of the adelic unitary group on 𝔸^n by matrices.
Its multiplier is `New.weilMultiplier`, which satisfies the identity of
`New.Heisenberg.MultiplierAction` with trivial cocycle. -/
@[simps Δ]
def adelicAction : (adelicHeisenberg E s).MultiplierAction vacuumMeasure vacuumFn (G E s) where
  Δ := New.weilMultiplier
  beta_smul := by simp [adelicHeisenberg, adeleMatrix, ↓form_mulVec_mulVec]
  measurePreserving g :=
    -- Along `adelicSum` the action is the product of the real and the finite action.
    MeasurePreserving.of_semiconj ⟨by fun_prop, rfl⟩
      (MeasurePreserving.prod ((realAction (realSigns E s)).measurePreserving (blockU g.1))
        (finAction.measurePreserving g.2))
      (fun y ↦ (adeleMatrix_mulVec_adelicSum g y).symm) (by fun_prop)
  continuous_delta := Continuous.mul (by fun_prop [realMultiplier]) finAction.continuous_delta.snd'
  Δ_one := by simp [New.weilMultiplier, realMultiplier, finMultiplier_eq_one_of_mem]
  Δ_inv := by simp [New.weilMultiplier, realMultiplier, finMultiplier_inv, ← principalMinor_coe_inv]
  cocycle g h := by
    -- Multiply the cocycle identities of the real and of the finite action. Along `adelicSum` the
    -- double integral is the product of the real and the finite one.
    have h_mul := congr_arg₂ (· * ·)
      ((realAction (realSigns E s)).cocycle (blockU g.1) (blockU h.1)) (finAction.cocycle g.2 h.2)
    simpa only [New.weilMultiplier, ← realMultiplier_blockU, ← map_mul, ← map_inv,
      smul_eq_adeleMatrix_mulVec, ← map_add, OrthogonalSum.beta_equiv, realAction,
      (adelicSum E s).integral_eq_integral_prod, adeleMatrix_mulVec_adelicSum,
        OrthogonalSum.vac_equiv,
      ← integral_prod_mul, mul_mul_mul_comm _ _ (_ * _), mul_mul_mul_comm _ (realVac _),
      mul_mul_mul_comm _ (realMultiplier _)] using! h_mul.trans (one_mul 1)

end AdelicAction

end New

/-! ## The space 𝒮(V) and its operators -/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.New.Space _root_.Equiv _root_.GRHReadable.Circle _root_.Circle _root_.Complex
open scoped _root_.Classical

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (x y : n → 𝔸 E)

/-- The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
under the L¹ norm; it depends only on the signs of V. -/
def 𝒮 (_ : Space E n s) : Type _ := Model (adelicHeisenberg E s)
  deriving NormedAddCommGroup, NormedSpace ℂ, CompleteSpace

namespace Space

/-- The Heisenberg representation y ↦ ϱ(y) of (𝔸^n, β) on the Banach space 𝒮(V). -/
def heisenbergRep : (adelicHeisenberg E s).Rep (𝒮 V) := IsVacuum.heisenbergRep

/-- The Heisenberg operator of an adelic vector `y` on `𝒮 V`. -/
abbrev ϱ : 𝒮 V →L[ℂ] 𝒮 V := V.heisenbergRep.ρ y

/-- The Weil representation: the homomorphism from the adelic unitary group to the bounded operators
on 𝒮(V), ω(g)c = Δ(g) ∫ c(y) ϱ(gy) vac dy, where Δ is `New.weilMultiplier`. -/
def ω : G E s →* 𝒮 V →L[ℂ] 𝒮 V := weilRep adelicAction

/-- The bounded sesquilinear form ⟨c, c′⟩ = ∫ c̄ c′ over 𝔸^n on 𝒮(V), on the underlying integrable
functions, conjugate-linear in the first variable. -/
def dataInner : 𝒮 V →L⋆[ℂ] 𝒮 V →L[ℂ] ℂ := modelInner

/-- The vacuum: the function e (Gaussian times twisted lattice indicator) as an element of 𝒮(V). -/
def vacElem : 𝒮 V := IsVacuum.vacElem

end Space

/-! ### Real and finite coordinates -/

/-- The additive map from complex vectors indexed by pairs (infinite place τ, coordinate i) to 𝔸^n
that multiplies the coordinates at τ by (2π Im τ(ȷ))^(−1/2), ȷ being the element `j` of the Weil
data, and puts zero at the finite places. -/
def realVec : (InfinitePlace E × n → ℂ) →+ n → 𝔸 E :=
  AddMonoidHom.mk' (fun y i ↦ ((scaleIdele E).1.1 * fun w ↦ y (w, i), 0)) <| by
    simp [mul_add, funext_iff]

/-- The archimedean part of an adelic vector y in Fock coordinates: the complex numbers (2π Im
τ(ȷ))^{1/2}·y_{i,τ}, indexed by infinite places τ and coordinates i. -/
def realCoord (p : InfinitePlace E × n) : ℂ := (y p.2).1 p.1 / (scaleIdele E).val.1 p.1

/-- The adelic vector with finite part αx (α the finite idele of the Weil data) and zero real part,
for a finite adelic vector x. -/
def finVec (x : n → 𝔸f E) (i : n) : (InfinitePlace E → ℂ) × 𝔸f E := ((0, α.val * x i) : 𝔸 E)

omit [Fintype n] [DecidableEq n] in
/-- An adelic vector `y` is the real vector of its archimedean coordinates plus its finite part. -/
lemma realVec_realCoord_add : realVec (realCoord y) + (fun i : n ↦ (0, (y i).2)) = y := by
  -- The real part is `κ * (y / κ)` with `κ = scaleIdele E`, and `κ ≠ 0` at every infinite place.
  have h_ne (w : InfinitePlace E) : (scaleIdele E).val.1 w ≠ 0 := by
    grind [conj_scaleIdele_mul]
  ext <;> simp [realVec, realCoord, mul_div_cancel₀ _ (h_ne _)]

/-- Along `adelicSum`, real coordinates `y` with zero finite part give the adelic vector
`realVec y`. -/
@[simp]
lemma adelicSum_real_eq_realVec (s : n → ℤˣ) (y : InfinitePlace E × n → ℂ) :
    (adelicSum E (n := n) s).equiv (y, 0) = realVec y := by
  ext i <;> simp [adelicSum, realVec]

/-- The coercion to `ℂ` of a finite product of elements of the circle is the product of their
coercions. -/
lemma _root_.GRHReadable.Circle.coe_prod {ι : Type*} (t : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ t, f i : Circle) : ℂ) = ∏ i ∈ t, (f i : ℂ) :=
  map_prod Circle.coeHom f t

/-- The bicharacter `β` of the adelic Heisenberg datum of signs `s` is the product, over the
coordinates `i`, of the bicharacters of the lines of sign `s i`. -/
lemma adelicHeisenberg_beta_eq_prod :
    (adelicHeisenberg E s).β x y =
      ∏ i : n,
        (adelicHeisenberg E fun _ : Unit ↦ s i).β (fun _ : Unit ↦ x i) fun _ : Unit ↦ y i := by
  -- The character `stdAddChar E` turns the sum over coordinates into a product.
  simp [adelicHeisenberg, stdForm, dotProduct, mulVec_diagonal, mul_sum, AddChar.map_sum_eq_prod,
    Circle.coe_prod]

omit [DecidableEq n] in
/-- The vacuum function of `𝔸^n` is the product, over the coordinates, of the vacuum functions of
the lines. -/
lemma vacuumFn_eq_prod : vacuumFn x = ∏ i : n, vacuumFn fun _ : Unit ↦ x i := by
  -- The indicator, the Gaussian and the character `ψf E` each factor over the coordinates.
  simp [vacuumFn, prod_ite_zero, ← Complex.exp_sum, mul_sum,
    prod_mul_distrib, AddChar.map_sum_eq_prod, Circle.coe_prod]

end New

/-! ## Laws of the Weil representation -/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (g : G E s) (x y : n → 𝔸 E) (f f' : 𝒮 V)

/-- The Weil representation `(g, f) ↦ ω(g) f` is jointly continuous. -/
@[fun_prop]
lemma continuous_omega : Continuous fun p : G E s × 𝒮 V ↦ V.ω p.1 p.2 := continuous_weilRep ..

/-- The Weil operators intertwine the Heisenberg operators: ω(g)ϱ(x)f = ϱ(gx)ω(g)f for g in G, x
an adelic vector and f in 𝒮(V). -/
lemma omega_rho : V.ω g (V.ϱ x f) = V.ϱ (g.adeleMatrix *ᵥ x) (V.ω g f) := weilRep_heisenbergOp ..

/-- The Heisenberg operators `ϱ x` keep the inner product. -/
lemma dataInner_rho : V.dataInner (V.ϱ x f) (V.ϱ x f') = V.dataInner f f' :=
  modelInner_heisenbergOp ..

/-- The Weil operators `ω g` keep the inner product. -/
lemma dataInner_omega : V.dataInner (V.ω g f) (V.ω g f') = V.dataInner f f' := modelInner_weilRep ..

/-- The inner product is definite: `⟨f, f⟩ = 0` forces `f = 0`. -/
lemma eq_zero_of_dataInner_self {f : 𝒮 V} : V.dataInner f f = 0 → f = 0 :=
  eq_zero_of_modelInner_self

/-- The vacuum has inner square one. -/
lemma dataInner_vacElem_vacElem : V.dataInner V.vacElem V.vacElem = 1 := by
  -- Pairing with the vacuum evaluates the vacuum function at `0`, where it is `1`.
  have h_eval : V.dataInner V.vacElem V.vacElem =
      (Heisenberg.IsVacuum.vacElem : Model (adelicHeisenberg E s)) 0 := modelInner_vacElem ..
  simp [h_eval, vacuumFn]

/-- The Heisenberg matrix coefficient of `vacElem` at `y` is the vacuum function `New.vacuumFn` at
`y`. -/
lemma dataInner_vacElem_rho_vacElem : V.dataInner V.vacElem (V.ϱ y V.vacElem) = vacuumFn y := by
  -- Conjugating swaps the arguments, the reproducing property gives the value of the vacuum
  -- function at `y`, and that function is real. `erw`: the rewrites must see through `V.dataInner`,
  -- `V.ϱ` and `V.vacElem`.
  erw [← conj_modelInner, modelInner_heisenbergOp_vacElem, (adelicSum E s).isVacuum.conj_apply]

/-- For a hermitian space `V` over a CM field `E` with Weil data, and `g` in the adelic unitary
group `G E s`, let `vacElem` be the vacuum vector of `𝒮 V` (a Gaussian times a twisted lattice
indicator). The matrix coefficient ⟨vac, ω(g) vac⟩ (`dataInner`, conjugate-linear in the first
variable) equals (conj Δ(g))⁻¹. Here Δ(g) = Δ_f(g_f) ∏_w conj(det d_w) is the multiplier
`New.weilMultiplier`, with d_w the block of g_w on the coordinates of sign −1. -/
lemma dataInner_vacElem_omega_vacElem :
    V.dataInner V.vacElem (V.ω g V.vacElem) = (conj (weilMultiplier g))⁻¹ := by
  -- Pairing with the vacuum evaluates `ω g vacElem` at `0`.
  have h_eval : V.dataInner V.vacElem (V.ω g V.vacElem) =
      weilRep adelicAction g Heisenberg.IsVacuum.vacElem 0 := modelInner_vacElem ..
  rw [h_eval]
  exact eq_inv_of_mul_eq_one_right (conj_delta_mul_weilRep_vacElem adelicAction g)

end New.Space

/-!
## Existence and uniqueness of theta functionals

The tool is Fourier analysis on the compact quotient of `𝔸^n` by `Λ = V.ratVectors`, whose
characters are `x ↦ β x (V.vecAtPoint γ) ^ 2`, `γ ∈ E^n` (`New.Space.isDualFamily_beta_sq`).
-/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.ComplexOrder _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (ℓ ℓ' θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ)

/-- The rational points of V: the additive subgroup of 𝔸^n of the vectors x⁻¹y, y in E^n, where x is
the point `V.x` of V. -/
noncomputable def ratVectors : AddSubgroup (n → 𝔸 E) := V.vecAtPoint.toAddMonoidHom.range

omit [WeilData E] in
/-- An adelic vector `y` is a rational vector of `V` exactly when `V.x *ᵥ y` has rational
coordinates. -/
lemma mem_ratVectors_iff {y : n → 𝔸 E} : y ∈ V.ratVectors ↔ V.x *ᵥ y ∈ New.ratVectors E n :=
  exists_congr fun _ ↦ inv_smul_eq_iff (g := V.x)

instance instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors : CompactSpace ((n → 𝔸 E) ⧸ V.ratVectors) := by
  -- Multiplication by `V.x⁻¹` carries the lattice `ratVectors E n`, which is cocompact, onto
  -- `V.ratVectors`.
  have e : ((n → 𝔸 E) ⧸ New.ratVectors E n) ≃ₜ ((n → 𝔸 E) ⧸ V.ratVectors) := by
    refine Homeomorph.Quotient.congr (.smul V.x⁻¹) ?_
    simp [QuotientAddGroup.leftRel_eq, mem_ratVectors_iff, mulVec_neg, Units.smul_def, mulVec_add]
  exact e.compactSpace

/-- The rational points of V are isotropic: the bicharacter β of `adelicHeisenberg E s` is `1` on
pairs of them. -/
lemma beta_vecAtPoint_eq_one (x y : n → E) :
    (adelicHeisenberg E s).β (V.vecAtPoint x) (V.vecAtPoint y) = 1 := by
  simp [adelicHeisenberg, stdForm_vecAtPoint, ← map_mul]

/-! ### Invariant functionals and the summation formula -/

/-- A bounded functional ℓ on `Model (adelicHeisenberg E s)` is invariant under the rational
Heisenberg operators: ℓ(ρ(γ)v) = ℓ(v) for all v and all γ in `V.ratVectors`, where ρ(γ) =
`heisenbergOp γ` is the Heisenberg operator of γ. -/
def IsRatInvariant : Prop :=
  ∀ᵉ (γ ∈ V.ratVectors) (v : Model (adelicHeisenberg E s)), ℓ (heisenbergOp γ v) = ℓ v

/-- A theta functional of V: a bounded functional θ on `Model (adelicHeisenberg E s)` such that
(1) θ is invariant under the rational Heisenberg operators (`IsRatInvariant`), and
(2) the mean of |θ(ρ(x) vac)|² over x in 𝔸^n modulo `V.ratVectors` (`quotMean`, for the Haar
probability measure of the quotient) is 1. -/
def IsThetaFunctional : Prop :=
  V.IsRatInvariant θ ∧
  quotMean V.ratVectors (fun x : n → 𝔸 E ↦
    θ (heisenbergOp x IsVacuum.vacElem) * conj (θ (heisenbergOp x IsVacuum.vacElem))) = 1

variable {V ℓ ℓ' θ}

lemma IsThetaFunctional.isRatInvariant (h : V.IsThetaFunctional θ) : V.IsRatInvariant θ := h.1

/-- For a theta functional θ, the mean of |θ(ρ(x) vac)|² over 𝔸^n modulo the rational points
is 1. -/
lemma IsThetaFunctional.quotMean_eq_one (h : V.IsThetaFunctional θ) :
    quotMean V.ratVectors (fun x : n → 𝔸 E ↦
      θ (heisenbergOp x IsVacuum.vacElem) * conj (θ (heisenbergOp x IsVacuum.vacElem))) = 1 :=
  h.2

/-- Self-duality of the rational points: let β(x, y) = ψ(½ȷ h(y, x)) be the bicharacter of
`adelicHeisenberg E s`, with h the hermitian form of matrix `stdForm E s`, and let
`V.vecAtPoint γ = x⁻¹γ` for the point `x` of V. Then `γ ↦ (x ↦ β x (V.vecAtPoint γ) ^ 2)` is an
injective homomorphism from `E^n` to the unitary characters of `𝔸^n` trivial on `V.ratVectors`, and
the common kernel of these characters lies in `V.ratVectors`. The square removes the factor `1 / 2`
in `β`. -/
lemma isDualFamily_beta_sq :
    IsDualFamily V.ratVectors fun (γ : n → E) (x : n → 𝔸 E) ↦
      (adelicHeisenberg E s).β x (V.vecAtPoint γ) ^ 2 := by
  -- Throughout, `β x y ^ 2 = stdAddChar (j * star y ⬝ᵥ stdForm *ᵥ x)`.
  have β_sq (x y : n → 𝔸 E) :
      (adelicHeisenberg E s).β x y ^ 2 = stdAddChar E (toAdele j * star y ⬝ᵥ stdForm E s *ᵥ x) := by
    simp [adelicHeisenberg, sq, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← add_mul, ← map_add]
  refine
    { periodic := fun γ ↦ ⟨(adelicHeisenberg E s).cont.curry_left.pow 2, ?_⟩
      add_left := fun γ δ x ↦ by simp [mul_pow, add_right]
      add_right := fun γ x y ↦ by simp [mul_pow, add_left]
      norm_eq_one := fun γ x ↦ by simp [norm_eq_one]
      mem_of_forall_eq_one := fun x hx ↦ ?_
      eq_zero_of_forall_eq_one := fun γ hγ ↦ ?_ }
  · -- Periodicity holds since `V.ratVectors` is isotropic for `β`.
    simp [ratVectors, beta_vecAtPoint_eq_one, add_left]
  · -- Separation: the character of `γ = J⁻¹ *ᵥ single i (star (j⁻¹ * a))` takes the value
    -- `stdAddChar (a * (V.x *ᵥ x) i)` at `x`, so every coordinate of `V.x *ᵥ x` is rational.
    refine V.mem_ratVectors_iff.mpr (mem_ratVectors.mpr fun i ↦
      mem_ratAdeles_of_stdAddChar_eq_one fun a ↦ ?_)
    have h_arg : toAdele j * star (V.vecAtPoint (V.J⁻¹ *ᵥ Pi.single i (star (j⁻¹ * a)))) ⬝ᵥ
        stdForm E s *ᵥ x = toAdele a * (V.x *ᵥ x) i := by
      -- `-mulVec_single` keeps `V.J⁻¹ *ᵥ Pi.single i _` whole, so that `map_J_inv` applies.
      simp [vecAtPoint, comp_def, ← map_mul, ← mul_assoc (toAdele j), j_ne_zero, mul_assoc,
        map_J_inv, star_mulVec_dotProduct, RingHom.map_mulVec, -mulVec_single,
        Pi.apply_single fun _ ↦ toAdele (E := E)]
    have h_test := hx (V.J⁻¹ *ᵥ Pi.single i (star (j⁻¹ * a)))
    rw [β_sq, h_arg] at h_test
    simpa [Circle.ext_iff] using h_test
  · -- Injectivity: testing on `x = stdForm *ᵥ j⁻¹ u w` gives
    -- `stdAddChar (u * star (V.vecAtPoint γ) ⬝ᵥ w) = 1` for all `u`, so `star (V.vecAtPoint γ)` is
    -- orthogonal to all `w`.
    have h_zero : star (V.vecAtPoint γ) = 0 := by
      refine dotProduct_eq_zero _ fun w ↦ eq_zero_of_forall_stdAddChar_eq_one fun u ↦ ?_
      simpa [β_sq, Circle.ext_iff, ← map_mul, ← mul_assoc (toAdele j), j_ne_zero]
        using hγ (stdForm E s *ᵥ toAdele (j⁻¹ : E) • u • w)
    exact V.vecAtPoint_injective (by simpa using h_zero)

/-- For f', f in the model, the series of ⟨f', ρ(x⁻¹γ) f⟩ over the rational vectors γ ∈ E^n is
summable. -/
lemma summable_modelInner (f' f : Model (adelicHeisenberg E s)) :
    Summable fun γ : n → E ↦ modelInner f' (heisenbergOp (V.vecAtPoint γ) f) := by
  -- Superpose `f` from translates of the vacuum; the coefficients of `f'` on these are values of
  -- `f'`, and their sums over translates of the rational points are bounded. `wiener_bound` does
  -- both steps: the sum is at most `M * ‖f‖` times the number of rational points in a compact set
  -- `B`, which is finite.
  have h_vac_ne : (IsVacuum.vacElem : Model (adelicHeisenberg E s)) 0 ≠ 0 := by simp [vacuumFn]
  have h_int : Integrable f' vacuumMeasure := f'.prop.left
  -- The coefficient of `f'` on a translate of the vacuum is a value of `f'`.
  have h_norm (z x : n → 𝔸 E) :
      ‖modelInner f' (heisenbergOp (z + ContinuousAddMonoidHom.id (n → 𝔸 E) x) IsVacuum.vacElem)‖ₑ =
        ‖f' (id z + x)‖ₑ := by
    rw [← conj_modelInner, modelInner_heisenbergOp_vacElem, RCLike.enorm_conj]
    simp only [ContinuousAddMonoidHom.id_toFun, id_eq]
  obtain ⟨B, hB, M, hM⟩ :=
    wiener_bound (modelInner f') h_vac_ne (ContinuousAddMonoidHom.id (n → 𝔸 E)) h_int id h_norm
  -- Wiener's bound, with the rational points `E ^ n` as index group, at `f`.
  have h_bound : ∑' γ : n → E, ‖modelInner f' (heisenbergOp (V.vecAtPoint γ) f)‖ₑ ≤
      (V.vecAtPoint ⁻¹' B).encard * M * ‖f‖ₑ :=
    hM V.vecAtPoint.toAddMonoidHom f
  have h_fin : (V.vecAtPoint ⁻¹' B).Finite :=
    isCovolOneLattice_ratVectors.finite_preimage (hB.preimage_smul V.x⁻¹)
  rw [← h_fin.cast_ncard_eq] at h_bound
  exact .of_enorm (ne_top_of_le_ne_top (by simp [ENNReal.mul_ne_top]) h_bound)

namespace IsRatInvariant

/-- For rationally invariant functionals ℓ', ℓ, the function x ↦ ℓ(ρ(x) f) · conj(ℓ'(ρ(x) f')) is
continuous and periodic under `V.ratVectors`. -/
lemma isContPeriodic (hℓ' : V.IsRatInvariant ℓ') (hℓ : V.IsRatInvariant ℓ)
    (f' f : Model (adelicHeisenberg E s)) :
    IsContPeriodic V.ratVectors fun x : n → 𝔸 E ↦
      ℓ (heisenbergOp x f) * conj (ℓ' (heisenbergOp x f')) := by
  refine ⟨by fun_prop, fun γ hγ x ↦ ?_⟩
  -- `heisenbergOp (γ + x)` is `heisenbergOp γ ∘ heisenbergOp x` up to a factor of modulus one,
  -- which cancels against its conjugate.
  have h_inv (v w : Model (adelicHeisenberg E s)) :
      ℓ (heisenbergOp γ v) * conj (ℓ' (heisenbergOp γ w)) = ℓ v * conj (ℓ' w) := by
    rw [hℓ γ hγ, hℓ' γ hγ]
  simpa [mul_mul_mul_comm, Rep.mul] using h_inv (heisenbergOp x f) (heisenbergOp x f')

/-- For rationally invariant functionals `ℓ'`, `ℓ`, the mean of `ℓ (ρ x f) * conj (ℓ' (ρ x f'))`
over `x` modulo the rational points is `c ⟨f', f⟩`, where `c` is the same mean for
`f' = f = vacElem`. -/
lemma quotMean_eq_mul_modelInner (hℓ' : V.IsRatInvariant ℓ') (hℓ : V.IsRatInvariant ℓ) {c : ℂ}
    (hc : quotMean V.ratVectors (fun x : n → 𝔸 E ↦
      ℓ (heisenbergOp x IsVacuum.vacElem) * conj (ℓ' (heisenbergOp x IsVacuum.vacElem))) = c)
    (f' f : Model (adelicHeisenberg E s)) :
    quotMean V.ratVectors (fun x : n → 𝔸 E ↦ ℓ (heisenbergOp x f) * conj (ℓ' (heisenbergOp x f'))) =
      c * modelInner f' f := by
  -- Apply the uniqueness of the invariant form (`integral_form_eq_mul_modelInner`) to the mean of
  -- the sesquilinear forms `(f', f) ↦ conj (ℓ' (heisenbergOp z f')) * ℓ (heisenbergOp z f)`.
  subst hc
  refine integral_form_eq_mul_modelInner
    (fun z : (n → 𝔸 E) ⧸ V.ratVectors ↦
      (innerSL ℂ).bilinearComp (ℓ' ∘L heisenbergOp z.out) (ℓ ∘L heisenbergOp z.out))
    (fun v w ↦ (hℓ'.isContPeriodic hℓ v w).integrable_out) (fun x v w ↦ ?_) f' f
  -- Invariance: the factors of β have modulus one and cancel, and the mean is translation
  -- invariant.
  simpa [quotMean, mul_mul_mul_comm, Rep.mul] using quotMean_translate (hℓ'.isContPeriodic hℓ v w) x

/-- The summation formula. For rationally invariant functionals `ℓ'`, `ℓ`, let `c` be the mean of
`ℓ (ρ x vacElem) * conj (ℓ' (ρ x vacElem))` over `x` modulo the rational points. Then the series of
`c ⟨f', ρ (V.vecAtPoint γ) f⟩` over `γ ∈ E^n` converges to `ℓ f * conj (ℓ' f')`. -/
lemma hasSum_modelInner (hℓ' : V.IsRatInvariant ℓ') (hℓ : V.IsRatInvariant ℓ) {c : ℂ}
    (hc : quotMean V.ratVectors (fun x : n → 𝔸 E ↦
      ℓ (heisenbergOp x IsVacuum.vacElem) * conj (ℓ' (heisenbergOp x IsVacuum.vacElem))) = c)
    (f' f : Model (adelicHeisenberg E s)) :
    HasSum (fun γ : n → E ↦ c * modelInner f' (heisenbergOp (V.vecAtPoint γ) f))
      (ℓ f * conj (ℓ' f')) := by
  -- Fourier inversion at `0` for the periodic function of `isContPeriodic`. Its Fourier
  -- coefficients come from `quotMean_eq_mul_modelInner` for the pair `f'`, `heisenbergOp γ f`:
  -- commuting `heisenbergOp γ` past `heisenbergOp x` gives the factor `β x γ ^ 2`, and `ℓ` absorbs
  -- `heisenbergOp γ`.
  have h_coeff (γ : n → E) :
      c * modelInner f' (heisenbergOp (V.vecAtPoint γ) f) = quotMean V.ratVectors fun x : n → 𝔸 E ↦
      (adelicHeisenberg E s).β x (V.vecAtPoint γ) ^ 2 *
        (ℓ (heisenbergOp x f) * conj (ℓ' (heisenbergOp x f'))) := by
    rw [← hℓ'.quotMean_eq_mul_modelInner hℓ hc]
    congr with x
    simp [← hℓ (V.vecAtPoint γ) ⟨γ, rfl⟩ (heisenbergOp x f), add_comm, field, mul_assoc, Rep.mul]
  simpa using
    isDualFamily_beta_sq.fourier_inversion (hℓ'.isContPeriodic hℓ f' f)
      ((summable_modelInner f' f).mul_left c) h_coeff 0

end IsRatInvariant

/-- For u in the model, the partial sums of the functionals `f ↦ ⟨u, ρ (V.vecAtPoint γ) f⟩` over
finite sets of γ ∈ E^n converge pointwise to the full series. -/
lemma tendsto_sum_modelInner_heisenbergOp (V : Space E n s)
    (u : Model (adelicHeisenberg E s)) :
    Filter.Tendsto
      (fun (S : Finset (n → E)) (f : Model (adelicHeisenberg E s)) ↦
        (∑ γ ∈ S, modelInner u ∘L heisenbergOp (V.vecAtPoint γ)) f)
      Filter.atTop (nhds fun f : Model (adelicHeisenberg E s) ↦
        ∑' γ : n → E, modelInner u (heisenbergOp (V.vecAtPoint γ) f)) := by
  -- `HasSum` is, by definition, the convergence of the partial sums over finite sets.
  refine tendsto_pi_nhds.2 fun f ↦ ?_
  simpa [HasSum] using (summable_modelInner u f).hasSum

/-- For u in the model, the bounded functional `f ↦ ∑' γ, ⟨u, ρ (V.vecAtPoint γ) f⟩`, a sum over the
rational vectors γ ∈ E^n. -/
noncomputable def ratSum (V : Space E n s) (u : Model (adelicHeisenberg E s)) :
    Model (adelicHeisenberg E s) →L[ℂ] ℂ :=
  continuousLinearMapOfTendsto
    (fun S : Finset (n → E) ↦ ∑ γ ∈ S, modelInner u ∘L heisenbergOp (V.vecAtPoint γ))
    (tendsto_sum_modelInner_heisenbergOp V u)

lemma ratSum_apply (V : Space E n s) (u f : Model (adelicHeisenberg E s)) :
    V.ratSum u f = ∑' γ : n → E, modelInner u (heisenbergOp (V.vecAtPoint γ) f) :=
  rfl

/-- The functional `V.ratSum u` is rationally invariant: translating by a rational vector
reindexes the series, and the factors of β are `1` on rational vectors. -/
lemma isRatInvariant_ratSum (V : Space E n s) (u : Model (adelicHeisenberg E s)) :
    V.IsRatInvariant (V.ratSum u) := by
  rintro _ ⟨γ, rfl⟩ f
  simpa [ratSum_apply, beta_vecAtPoint_eq_one, Rep.mul] using
    (Equiv.addRight γ).tsum_eq fun δ ↦ modelInner u (heisenbergOp (V.vecAtPoint δ) f)

/-- Every space V has a theta functional: a bounded functional θ on `Model (adelicHeisenberg E s)`,
invariant under the rational Heisenberg operators, with |θ(ρ(x)vac)|² of mean 1 over 𝔸^n modulo the
rational points. -/
lemma exists_isThetaFunctional : ∃ θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ,
  V.IsThetaFunctional θ := by
  -- If no theta functional existed, no invariant functional could be normalised, so all would
  -- vanish. But summing `modelInner u` over the rational points gives an invariant functional
  -- `V.ratSum u`, and `V.ratSum u u` for `u = heisenbergOp (-a) vacElem` has mean `1` in `a`.
  by_contra! h_none
  have h_zero (ℓ : Model (adelicHeisenberg E s) →L[ℂ] ℂ) (hℓ : V.IsRatInvariant ℓ)
      (u : Model (adelicHeisenberg E s)) : ℓ u = 0 := by
    -- The mean that normalises `ℓ` is nonnegative, so it is `r * star r` for some `r`.
    have h_mean_nonneg : 0 ≤ quotMean V.ratVectors
        (fun x : n → 𝔸 E ↦ ℓ (heisenbergOp x IsVacuum.vacElem) * conj
          (ℓ (heisenbergOp x IsVacuum.vacElem))) :=
      integral_nonneg fun q ↦ mul_star_self_nonneg (ℓ (heisenbergOp q.out IsVacuum.vacElem))
    obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp h_mean_nonneg
    by_cases hr0 : r = 0
    · -- By the summation formula with constant `0`, `ℓ u * conj (ℓ u) = 0`.
      simpa [hr0] using ((hℓ.hasSum_modelInner hℓ hr u u).tsum_eq).symm
    · -- Otherwise `r⁻¹ • ℓ` is a theta functional.
      have h_mean_scaled :
          quotMean V.ratVectors (fun x : n → 𝔸 E ↦
            (r⁻¹ • ℓ) (heisenbergOp x IsVacuum.vacElem) *
              conj ((r⁻¹ • ℓ) (heisenbergOp x IsVacuum.vacElem))) = 1 := by
        simpa [mul_mul_mul_comm r⁻¹, hr, field] using hr0
      exact (h_none (r⁻¹ • ℓ) ⟨fun γ hγ f ↦ by simp [hℓ γ hγ f], h_mean_scaled⟩).elim
  -- `c γ` is the coefficient of the vacuum on its translate by the rational point `γ`.
  let c (γ : n → E) : ℂ :=
    modelInner (H := adelicHeisenberg E s) IsVacuum.vacElem
      (heisenbergOp (V.vecAtPoint γ) IsVacuum.vacElem)
  -- `V.ratSum u` for `u = heisenbergOp (-a) vacElem`, applied to `u`, is a Fourier series in `a`.
  have h_series (a : n → 𝔸 E) :
      ∑' γ : n → E, (adelicHeisenberg E s).β a (V.vecAtPoint γ) ^ 2 * c γ = 0 := by
    have h_term (γ : n → E) :
        (adelicHeisenberg E s).β a (V.vecAtPoint γ) ^ 2 * c γ =
          modelInner (H := adelicHeisenberg E s) (heisenbergOp (-a) IsVacuum.vacElem)
            (heisenbergOp (V.vecAtPoint γ) (heisenbergOp (-a) IsVacuum.vacElem)) := by
      simp [c, field, Rep.mul, add_right, self_eq_one]
    rw [tsum_congr h_term, ← ratSum_apply]
    exact h_zero _ (V.isRatInvariant_ratSum _) _
  -- The mean of this series over `a` is its term at `γ = 0`
  -- (`IsDualFamily.tsum_coeff_eq_quotMean`), which is `modelInner vacElem vacElem = 1`.
  have h_mean : ∑' γ : ({0} : Set (n → E)), c γ = quotMean V.ratVectors
      fun a : n → 𝔸 E ↦ ∑' γ : n → E, (adelicHeisenberg E s).β a (V.vecAtPoint γ) ^ 2 * c γ :=
    isDualFamily_beta_sq.tsum_coeff_eq_quotMean id (fun γ ↦ Set.mem_singleton_iff.symm)
      (summable_modelInner IsVacuum.vacElem IsVacuum.vacElem)
  -- So the mean is 1; but the series vanishes, so it is also 0.
  simp only [h_series, quotMean_const] at h_mean
  simp [c, vacuumFn] at h_mean

namespace IsThetaFunctional

/-! ### Uniqueness of the theta functional -/

/-- If θ is a theta functional of V, a vector `f` of the model is determined by its theta function
`x ↦ θ (ρ x f)` on `𝔸^n`. -/
lemma injective_apply_heisenbergOp (hθ : V.IsThetaFunctional θ) :
    Injective fun (f : Model (adelicHeisenberg E s)) (x : n → 𝔸 E) ↦ θ (heisenbergOp x f) := by
  refine fun f₁ f₂ h_eq ↦ eq_of_sub_eq_zero (eq_zero_of_modelInner_self ?_)
  -- By `IsRatInvariant.quotMean_eq_mul_modelInner` the square norm of `f₁ - f₂` is the mean of
  -- `|θ (heisenbergOp x (f₁ - f₂))|² = 0`.
  have h_vanish (x : n → 𝔸 E) : θ (heisenbergOp x (f₁ - f₂)) = 0 := by simp [congr_fun h_eq x]
  simpa only [h_vanish, zero_mul, quotMean_const, one_mul] using
    (hθ.isRatInvariant.quotMean_eq_mul_modelInner hθ.isRatInvariant hθ.quotMean_eq_one (f₁ - f₂)
      (f₁ - f₂)).symm

end IsThetaFunctional

end New.Space

/-!
## The theta functional of a space

* `New.lineTheta`, `New.exists_isThetaFunctional_signedSpace`: a theta functional of the standard
  space whose values on translates of the vacuum are products of rank one values; this fixes its
  phase.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.New.Space _root_.Equiv _root_.GRHReadable.Circle _root_.Circle _root_.Complex
open scoped _root_.Classical

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

/-! ### The theta functional of the standard space -/

/-- For a sign c and an adele a, the number θ(ϱ(a)vac), θ a chosen theta functional of the
standard line of sign c. -/
def lineTheta (c : ℤˣ) (a : 𝔸 E) : ℂ :=
  (signedSpace E fun _ ↦ c).exists_isThetaFunctional.choose
    (heisenbergOp (fun () ↦ a) IsVacuum.vacElem)

variable {n' : Type _} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}

namespace Space

/-- Transport of theta functionals. Let `θ` be a theta functional of `V`, and `T` a `σ`-semilinear
map that intertwines the Heisenberg operators along an isomorphism `φ` of adelic vectors. If `φ`
sends the rational vectors of `V₁` to those of `V` and `T vacElem` has inner square one, then
`σ ∘ θ ∘ T` is a theta functional of `V₁`. -/
lemma IsThetaFunctional.comp {V₁ : Space E n' s'} {θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ}
    {σ : ℂ →+* ℂ} [RingHomIsometric σ] [RingHomInvPair σ σ] (h : V.IsThetaFunctional θ)
    (T : Model (adelicHeisenberg E s') →SL[σ] Model (adelicHeisenberg E s))
    (φ : (n' → 𝔸 E) ≃ₜ+ (n → 𝔸 E)) (hφ : ∀ x ∈ V₁.ratVectors, φ x ∈ V.ratVectors)
    (hρ : ∀ (x : n' → 𝔸 E) (v : Model (adelicHeisenberg E s')),
      T (heisenbergOp x v) = heisenbergOp (φ x) (T v))
    (h_norm : modelInner (T IsVacuum.vacElem) (T IsVacuum.vacElem) = 1) :
    V₁.IsThetaFunctional (σ.toSemilinearMap.mkContinuous 1 (by simp) ∘SL θ ∘SL T) := by
  obtain ⟨h_inv, h_mean⟩ := h
  -- `T` carries `heisenbergOp γ` to `heisenbergOp (φ γ)`, and `θ` is invariant under the latter.
  refine ⟨fun γ hγ v ↦ by simp [hρ, h_inv (φ γ) (hφ γ hγ) (T v)], ?_⟩
  -- σ keeps absolute values, and the surjection induced by φ on the quotients keeps means.
  let F (x : n → 𝔸 E) : ℂ :=
    θ (heisenbergOp x (T IsVacuum.vacElem)) * star (θ (heisenbergOp x (T IsVacuum.vacElem)))
  calc
    _ = quotMean V₁.ratVectors fun x ↦ F (φ x) := by simp [F, hρ, mul_conj']
    _ = quotMean V.ratVectors F :=
      quotMean_comp _ (.mk' φ (map_add φ))
        (h_inv.isContPeriodic h_inv (T IsVacuum.vacElem) (T IsVacuum.vacElem)) hφ φ.surjective
        φ.continuous
    -- By `quotMean_eq_mul_modelInner`, the mean of `F` is the inner product of `T vacElem` with
    -- itself.
    _ = 1 := (h_inv.quotMean_eq_mul_modelInner h_inv h_mean _ _).trans (by rw [h_norm, one_mul])

/-! ### The choice of the theta functional of `V` -/

/-! ### Local operators -/

/-- The bounded bilinear map (v, f) ↦ v ⊗ f = ∫ v(y) ϱ(y)f dy, for v in the Fock space, f in
𝒮(V), y over real vectors in Fock coordinates. -/
def integrated : Model (realHeisenberg (realSigns E s)) →L[ℂ] 𝒮 V →L[ℂ] 𝒮 V :=
  (V.heisenbergRep.left (adelicSum E s)).integrated

/-- For a finite adelic vector x, the operator ϱ_f(x) = ψ(½c₀ȷαᾱ x*x) ϱ(αx) on 𝒮(V), α the finite
idele of the Weil data, where c₀ = `traceOneAdele` is integral with c₀ + c̄₀ = 1. The scalar is
`semichar x`; with it these operators represent the lattice Ô^n. -/
def finHeisenbergOp (x : n → 𝔸f E) : 𝒮 V →L[ℂ] 𝒮 V := stdLattice.semichar x • V.ϱ (finVec x)

/-- For a set S of finite places, the operator P^S on 𝒮(V): the mean over y in Ô^n of
`New.Space.finHeisenbergOp` at the part of y above S ∪ S̄. -/
def projOn (S : Set (FinPlace E)) : 𝒮 V →L[ℂ] 𝒮 V :=
  strongIntegral ((latticeMeasure E n).restrict (stdLattice E n)) fun y ↦
    V.finHeisenbergOp (idem S.conjClosure • y)

/-- The real vacuum projection: the bounded operator f ↦ ∫ exp(−|y|²/2) ϱ(y)f dy on 𝒮(V), y over
real vectors in Fock coordinates with measure `New.Fock.normalizedVolume`. -/
abbrev projReal : 𝒮 V →L[ℂ] 𝒮 V := V.integrated Fock.vacVector

end Space

end New

/-!
## Laws of theta functions

Convention: applying `f : 𝒮 V` to an adelic vector gives the theta function `f x = θ (ϱ x f)`, while
`f.1 x` is the value of the underlying integrable function.
-/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.Heisenberg.IsVacuum

attribute [simp] dataInner_rho dataInner_omega
  dataInner_vacElem_vacElem dataInner_vacElem_rho_vacElem dataInner_vacElem_omega_vacElem

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.PolynomialVectors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU
attribute [-simp] _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Polynomial vectors in Fock space: inner product, density and Weil derivative

The polynomial vectors v_P = `New.Fock.polyVector` ε P lie in the Fock space `New.Fock.fockSpace`
with signs ε. On this space U(ε) acts by the Weil representation ω₀ = `New.Fock.realWeil`.

## Main definitions and results

* `New.Fock.fockMatrixCoeff_raiseOp`, `New.Fock.fockMatrixCoeff_lowerOp`: how the operators
  `New.Fock.raiseOp`, `New.Fock.lowerOp` (multiplication by X_a or differentiation, according to
  the sign ε_a) move across ω₀(u) in a matrix coefficient `New.Fock.fockMatrixCoeff`.
* `New.Fock.fockInner_X_mul`, `New.Fock.fockInner_polyVector`: X_i is adjoint to ∂_i, so ⟨v_P, v_Q⟩
  is the Fischer pairing (P̄(∂)Q)(0). For monomials see `New.Fock.fockInner_polyVector_monomial`.
* `New.Fock.denseRange_polyVector`: the vectors v_P are dense.
* `New.Fock.hasDerivAt_realWeil`: along a curve in U(ε) through 1 with velocity Y, ω₀ has derivative
  v_Q on v_P, where Q = `New.Fock.weilDeriv` ε Y P.

The action of block diagonal isometries on the v_P by substitution is
`New.Fock.realWeil_polyVector_of_mem_blockDiagAlg` in `Lib.Weil.DualPair.WeilAction`.

Notions from other files:
* `New.Fock.vacVector`: The Gaussian exp(−|x|²/2) regarded as an element of the Fock space.
* `New.USign`: For a vector of signs ε, the unitary group U(J) of the diagonal matrix J=diag(ε).

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` for sources.
-/

namespace New.Fock

/-! ## The inner product of polynomial vectors and their density -/

section FockInnerProduct

open _root_.ComplexConjugate _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.Finset _root_.Finset _root_.MvPolynomial

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- For u in U(ε), the value at 0 of ω₀(u) applied to the vacuum `New.Fock.vacVector` is the inverse
of the principal minor of u on the coordinates of sign −1. -/
@[simp]
lemma realWeil_vacVector_apply_zero (u : USign ε) :
    realWeil u vacVector 0 = (principalMinor u (ε · = -1))⁻¹ := by
  -- By `conj_delta_mul_weilRep_vacElem`, the value at `0` times the conjugate of the multiplier
  -- `realMultiplier u` is `1`; and that multiplier is the conjugate of the minor.
  have h_mul : starRingEnd ℂ (realMultiplier u) * realWeil u vacVector 0 = 1 :=
    conj_delta_mul_weilRep_vacElem (A := realAction ε) (g := u)
  rw [eq_inv_of_mul_eq_one_right h_mul, realMultiplier, conj_conj]

/-- The matrix coefficient ⟨v_P, ω₀(u)v_Q⟩ of the Weil representation, for u in U(ε) and complex
polynomials P, Q with Fock vectors v_P, v_Q (`New.Fock.polyVector`, applied through the coercion
of polynomials to `New.Fock.fockSpace`). It is conjugate-linear in P. -/
@[simp]
noncomputable abbrev fockMatrixCoeff (u : USign ε) (P Q : MvPolynomial ι ℂ) : ℂ :=
  fockInner P (realWeil u Q)

end FockInnerProduct

/-!
## The derivative of the real Weil representation on polynomial vectors

`New.Fock.hasDerivAt_realWeil`: along a curve in U(ε) through 1 with velocity Y, ω₀ acts on v_P with
derivative v_Q, where Q = ∑ Y_ab A_a B_b P (`New.Fock.weilDeriv`). The two sides are compared
through their inner products with the dense family of the v_R, using
`New.Fock.fockMatrixCoeff_raiseOp` and `New.Fock.fockMatrixCoeff_lowerOp`.
-/

end New.Fock
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.SchwartzBruhat
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU
attribute [-simp] _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Schwartz–Bruhat functions on a set of places and the Schrödinger model there

Functions on finite adelic vectors that only see the components at a set `S` of finite places, and
the action of the Heisenberg group on them when `S` is disjoint from its conjugate.

* `New.IsSchwartzBruhat S Ψ`: `Ψ` is Schwartz–Bruhat above `S`. Examples are the indicator
  `New.boxIndicator` of the vectors integral on `S` and the coset functions `New.cosetIndicator`.
* `New.IsSchwartzBruhat.eq_sum_cosetIndicator`, `New.IsSchwartzBruhat.mem_of_cosets`: such a
  function is a finite linear combination of coset functions.
* `New.schrodingerAct`: the Schrödinger model, with the Heisenberg law
  `New.schrodingerAct_schrodingerAct`. `New.semichar_smul_schrodingerAct` gives its form in the
  normalisation that represents the lattice, and its vacuum is the box function
  (`New.schrodingerAct_boxIndicator`).
* `New.Space.mem_range_schrodingerCombination`: every Schwartz–Bruhat function above `S` is a finite
  combination of Heisenberg translates of the box function.

Notions from other files:
* `New.idem S`: the finite adele with component 1 at the places of `S` and 0 elsewhere, so that
  `idem S • x` is the part of `x` at `S`.
* `New.stdLattice.selfDualAddChar`: a character of the finite adeles for which `Ô^n` is its own dual
  under the pairing `selfDualAddChar E (y* x)`.
* `Set.conjClosure`: the set `S ∪ S̄` of the places in `S` and their complex conjugates;
  `Set.IsConjDisjoint S` says that `S` and `S̄` are disjoint.
* `New.stdLattice.half` is `1 / 2`, `New.stdLattice.traceOneAdele` an integer `c₀` with
  `c₀ + c̄₀ = 1`, and `New.stdLattice.semichar x` is `selfDualAddChar E (c₀ / 2 * x* x)`.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.Filter _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup _root_.QuotientAddGroup _root_.OpenAddSubgroup _root_.Quotient _root_.QuotientAddGroup.Quotient _root_.GRHReadable.New.stdLattice _root_.Submodule _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Prod

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  (n : Type*) [Fintype n] [DecidableEq n] (S : Set (FinPlace E))

/-! ### The box, coset functions and the partial determinant -/

/-- The additive group of finite adelic n-vectors that are integral at every place of S. -/
def integralBox : AddSubgroup (n → 𝔸f E) :=
  (stdLattice E n).comap (idem S • AddMonoidHom.id (n → 𝔸f E))

open scoped _root_.Classical in
/-- The complex-valued indicator function of the finite adelic n-vectors that are integral at
every place of S. -/
def boxIndicator (x : n → 𝔸f E) : ℂ := if x ∈ integralBox n S then (1 : ℂ) else 0

variable {n}

/-- Ψ is Schwartz–Bruhat above S: it depends only on the components at S, is locally constant,
and the S-parts of its support lie in a compact set. -/
@[local grind]
class IsSchwartzBruhat (Ψ : (n → 𝔸f E) → ℂ) where
  /-- `Ψ x` depends only on the components of `x` at the places of `S`. -/
  idem_smul (x : n → 𝔸f E) : Ψ (idem S • x) = Ψ x
  /-- `Ψ` is locally constant. -/
  locally_constant : IsLocallyConstant Ψ
  /-- On the support of `Ψ`, the part of `x` at the places of `S` stays in a compact set. -/
  compact_support : ∃ C : Set (n → 𝔸f E), IsCompact C ∧ ∀ x : n → 𝔸f E, Ψ x ≠ 0 → idem S • x ∈ C

/-- The homomorphism sending g in GL_n of the finite adeles to the idele equal to det g at the
places of S and 1 elsewhere. -/
@[simps! apply_val_fst]
def detOn : GL n (𝔸f E) →* (𝔸 E)ˣ :=
  finIdeleIncl.comp (GeneralLinearGroup.det.comp (cutGL (idem_mul_self S)))

variable {S} (g : Gf E n) (hS : S.IsConjDisjoint) {Φ Ψ : (n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat S Ψ]

open scoped _root_.Classical in
omit [IsCMField E] [Fintype n] [DecidableEq n] in
@[simp]
lemma boxIndicator_apply (x : n → 𝔸f E) :
    boxIndicator n S x = (if x ∈ integralBox n S then 1 else 0) :=
  rfl

omit [IsCMField E] [Fintype n] [DecidableEq n] in
lemma mem_integralBox {x : n → 𝔸f E} : x ∈ integralBox n S ↔ ∀ i : n, idem S * x i ∈ Ô E := .rfl

open scoped _root_.Classical in
/-- The component of the idele `detOn S g` (`g` a finite adelic unitary point) at a finite place
`w`: `det g_w` if `w ∈ S`, and `1` otherwise. -/
@[simp]
lemma detOn_apply (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
    (detOn S g.val).val.2 w = (if w ∈ S then (g.atPlace w).val.det else 1) := by
  -- The simp writes the component as the determinant of the cut matrix at `w` (`↓` so that
  -- `RingHom.map_det` applies before the matrix is expanded); at `w ∈ S` it is `g_w`, else `1`.
  simp [detOn, ← evalAt_apply, map_add, Matrix.map_smul', cutGL, ↓ RingHom.map_det]
  by_cases hw : w ∈ S
  · simp [hw, evalAt_apply, Gf.atPlace]
  · simp [hw, evalAt_apply]

end

attribute [local grind] IsSchwartzBruhat

/-! ### The Schrödinger model -/

end New

end
end GRHReadable
end


