-- Prove2me | Definitions.hex_95.hex_de.Def_GRHReadableT148
-- name    : GRHReadableT148
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:44:59.552515+00:00
-- url     : https://prove2.me/theorems/95de9b48-7fe8-5053-8b48-1cd3a5d40149
-- title:
--   Definitions bundle GRHReadableT148 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 47 declarations of that development: 3 definitions, 1 instance and 43 theorems. The definitions and types are `GRHReadable.New.Exchange.modLift`, `GRHReadable.New.Exchange.modTransposedLift`, `GRHReadable.New.Space.vacuumProjFinPart`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.DiscreteSeries.Character.FormalDegree`, `Lib.DiscreteSeries.Character.OpenOrbitIntegral`, `Lib.SiegelWeil.Formula.LagrangianZeroTerms`, `Lib.SiegelWeil.Formula.WeilRange`, `Lib.SiegelWeil.OneVector.SiegelClassSum`, `Lib.Weil.CompactLift.ThetaKernelDefs`, `Lib.Weil.DualPair.MixedModel`, `Lib.Weil.DualPair.ThetaIntegrals`, `Lib.Weil.Periods.Equivariant`, `Lib.Weil.Seesaw`, `Lib.Weil.Unramified.HeckeTransfer`, `New.Reduction.Data.Magnitudes`, `New.Reduction.Data.Sizes`, `New.Spanning.Bessel.LargeFunction`, `New.UpperBound.Objects.Columns`.
--
--   **Imports.** It imports the bundles `GRHReadableT126`, `GRHReadableT127`, `GRHReadableT128`, `GRHReadableT129`, `GRHReadableT130` and `GRHReadableT131` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT161`, `GRHReadableT162`, `GRHReadableT164`, `GRHReadableT165` and `GRHReadableT166`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_05.hex_9a.Def_GRHReadableT126
import Definitions.hex_ed.hex_62.Def_GRHReadableT127
import Definitions.hex_24.hex_28.Def_GRHReadableT128
import Definitions.hex_ff.hex_5b.Def_GRHReadableT129
import Definitions.hex_f8.hex_0c.Def_GRHReadableT130
import Definitions.hex_cc.hex_1f.Def_GRHReadableT131

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.OpenOrbitIntegral
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Orbital integrals of discrete series coefficients and Weyl characters of U(n)

This file begins the computation of the orbital integrals of the discrete series coefficient
`New.HCParam.dsCoeff l` of `G = U(diag ε)` over the compact torus. Here `l = 2λ` is the parameter,
and `ε` is implicit in its type. If `l` has a gap then, at a point `x` of the torus with
`diag ε * x` accretive (`A` accretive: `A + Aᴴ` positive definite), the orbital integral is, up to a
constant of modulus one, a multiple of Weyl's character of `U(n)` of highest weight `λ - ρ`, minus
an error given by an integral over the unitary matrices outside the open orbit `G B`. Here `B` is
the group of invertible matrices that are upper triangular for `l`, that is, `b i j = 0` whenever
`l j < l i`; they are lower triangular when the coordinates are listed with `λ` decreasing. If `o`
reverses the order of `l`, the error is small at `diag(t ^ o i)` for small `t = 2⁻¹ ^ s`, so a
Laurent polynomial that is a multiple of it has no monomial of low level.

## Main definitions and results

* `New.le_norm_weightMinors_twoPowDiagConj`: for unitary `u`, if `f` decreases along `l` by steps of
  at least `|m|` and `h ≤ |l i - l j|`, a lower bound for `New.weightMinors l` at `u* diag(2^f) u`
  by its value at `diag(2^f)` and the entry `u i j`.
* `New.Orbital.orbital_eq_char_sub_offOrbitIntegral`: the formula for the orbital integral described
  above, with the error `New.Orbital.offOrbitIntegral`.
* `New.Orbital.coeff_eq_zero_of_low_level`: if `l` has a gap and `o` reverses its order, a Laurent
  polynomial that is a multiple of this error has no monomial of low level, by the bound
  `New.Orbital.exists_norm_offOrbitIntegral_le`.

Notions from other files:
* `New.HCParam.HasGap`: `l = 2λ` has distinct entries of the parity of `card n - 1`, and those of
  `λ` with different signs `ε` differ by at least `h`.
* `New.paramAddRho`: The integer vector `λ + ρ`, for ρ the half sum of the roots positive for `l`.
* `New.HCParam.dsCoeff`: The function c_λ on complex matrices given by Flensted-Jensen's integral
  `New.HCParam.flenstedJensen`; on K = U(diag ε) ∩ U(n) it is m_Λ with Λ = λ + ρ − 2ρ_c.
* `New.diagTorus`: For a tuple t of complex numbers of modulus one, the diagonal matrix diag(t) as
  an element of U(diag ε); `New.diagTorusK x` is diag(x) as an element of `maxCompactU 1`, which is
  U(n).
* `New.Orbital.torusEval`: For a tuple x of unit complex numbers, the algebra homomorphism from
  Laurent polynomials to ℂ sending the monomial of exponent ν to ∏ x_a^{ν_a}.

## Relation to the literature

This is part of the known computation of the discrete series character on the compact Cartan
subgroup by orbital integrals, see `Lib.DiscreteSeries.Character.FormalDegree`.
-/

/-!
## Principal minors of conjugated diagonal matrices

Conventions: `New.weightMinors l g` is the product over `t ∈ ℤ` of the principal minors
`New.principalMinor` of `g` on `{i | t ≤ l i}`, those with `t ≤ 0` divided by `det g`.
-/

section SectorBound

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.ComplexOrder

namespace New

variable {n : Type _} [Fintype n] [DecidableEq n] (u : GL n ℂ) (f : n → ℤ)

/-- Let `u` be unitary, let `f a + |m| ≤ f c` whenever `l c < l a`, let `h ≤ |l i - l j|` and
`l j ≤ l i`, and let `t` exceed some value of `l`. The minor of `u* diag(2^f) u` on `{k | t ≤ l k}`
is at least that of `diag(2^f)`, times `|u i j|² 2^m` if this set separates `i` from `j` with
`l i - h < t ≤ l i`. -/
lemma norm_principalMinor_mul_gain_le (h : ℕ) (u : GL n ℂ) (l f : n → ℤ) (i j : n) (m : ℤ) {t : ℤ}
    (hu : uᴴ = u.val⁻¹) (hf : ∀ a c : n, l c < l a → f a + |m| ≤ f c)
    (h_gap : h ≤ |l i - l j|) (hij : l j ≤ l i) (ht : ∃ a : n, l a < t) :
    (‖principalMinor (twoPowDiagConj 1 f) (t ≤ l ·)‖ *
        if t ∈ Ioc (l i - h) (l i) then ‖u i j‖ ^ 2 * 2 ^ m else 1) ≤
      ‖principalMinor (twoPowDiagConj u f) (t ≤ l ·)‖ := by
  -- truncate `f` at its least value `f c` outside the minor; inside it `f ≤ f c - |m|`
  obtain ⟨c, hc⟩ := exists_min_image ({k | l k < t} : Finset n) f (ht.imp (by simp))
  have inside (k : n) : l c < l k → f k + |m| ≤ f c := hf k c
  let g : n → ℤ := f ⊓ fun _ : n ↦ f c
  -- `q` is `{j}` if `l i - h < t ≤ l i` and empty otherwise; `p` is the rest outside the minor
  let q (k : n) : Prop := t ∈ Ioc (l i - h) (l i) ∧ k = j
  let p (k : n) : Prop := l k < t ∧ ¬q k
  have gain : (if t ∈ Ioc (l i - h) (l i) then ‖u i j‖ ^ 2 * 2 ^ m else 1) ≤
      (∏ k : n, if q k then (2 : ℝ) ^ f c else 1) *
        ‖principalMinor (twoPowDiagConj u g)⁻¹ q‖ := by
    grw [inv_twoPowDiagConj u g hu, ← re_le_norm]
    split_ifs with hsep
    · -- the `(j, j)` entry of the inverse is at least its term `‖u i j‖ ^ 2 * 2 ^ (-g i)`,
      -- and `m ≤ f c - g i` because `i` lies inside the minor
      have h_entry : principalMinor (twoPowDiagConj u (-g)) (· = j) =
          ((∑ k : n, ‖u k j‖ ^ 2 * 2 ^ (-g k) : ℝ) : ℂ) := by
        simp [principalMinor, default, toSquareBlockProp, mul_apply, diagonal, ← conj_mul',
          mul_right_comm]
      have h_exp : m ≤ f c + -g i := by grind [Pi.inf_apply, inside i]
      simp only [q, hsep, true_and, Fintype.prod_ite_eq', h_entry, ofReal_re]
      grw [← single_le_sum (fun _ _ ↦ by positivity) (mem_univ i), mul_left_comm,
        ← zpow_add₀ two_ne_zero, ← zpow_le_zpow_right₀ one_le_two h_exp]
    · simp only [q, hsep, false_and, ite_false, prod_const_one, one_mul]
      simp [principalMinor]
  -- Jacobi: the minor of the inverse on `q` is the minor on the complement over the determinant.
  -- Fischer: split the complement into `p` and `{k | t ≤ l k}`. Then use `g ≤ f c` and `g ≤ f`.
  have jacobi : ‖principalMinor (twoPowDiagConj u g)⁻¹ q‖ ≤
      ‖principalMinor (twoPowDiagConj u fun _ ↦ f c) p‖ *
        ‖principalMinor (twoPowDiagConj u f) (t ≤ l ·)‖ / ‖(twoPowDiagConj 1 g).det‖ := by
    grw [jacobi_complementary_minor (det_twoPowDiagConj_ne_zero u g), norm_div,
      fischer_inequality (posSemidef_twoPowDiagConj u g) p (t ≤ l ·) (by grind) (by grind),
      norm_principalMinor_twoPowDiagConj_mono u (f := g) (g := fun _ ↦ f c) inf_le_right p,
      norm_principalMinor_twoPowDiagConj_mono u (f := g) (g := f) inf_le_left (t ≤ l ·),
      det_twoPowDiagConj u g hu]
  -- `u` is unitary, so the remaining factors are products of powers of `2`; they cancel index by
  -- index, as `g` is `f` inside the minor and `f c` outside
  have cancel : ‖principalMinor (twoPowDiagConj 1 f) (t ≤ l ·)‖ *
      (∏ k : n, if q k then (2 : ℝ) ^ f c else 1) *
      ‖principalMinor (twoPowDiagConj u fun _ ↦ f c) p‖ / ‖(twoPowDiagConj 1 g).det‖ = 1 :=
    calc _ = ∏ k : n, (if t ≤ l k then (2 : ℝ) ^ f k else 1) * (if q k then 2 ^ f c else 1) *
          (if p k then 2 ^ f c else 1) / 2 ^ g k := by
          simp [g, principalMinor_eq_det, ← diagonal_one, ← smul_eq_mul_diagonal, hu,
            ← diagonal_smul, div_eq_inv_mul, ← mul_assoc, ← prod_inv_distrib, ← prod_mul_distrib,
            sub_ite, apply_ite norm]
      _ = 1 := prod_eq_one (by grind [zpow_ne_zero, Pi.inf_apply])
  grw [gain, jacobi]
  linear_combination ‖principalMinor (twoPowDiagConj u f) (t ≤ l ·)‖ * cancel

end New

end SectorBound

/-!
## The orbital integral as a Weyl character minus an off-orbit error

The level of an exponent `γ` for `o : n → ℤ` is `o ⬝ᵥ γ`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.FormalDegree
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harish-Chandra's formula for formal degrees and stable orbital integrals

`New.Orbital.formalDegree_eq_weylDimensionPoly` is Harish-Chandra's formula for the formal degree of
a discrete series of `G = U(diag ε)`, and `New.Orbital.neg_one_pow_mul_sum_integral_dsKernel` gives
the stable sum of the orbital integrals of `New.HCParam.dsKernel` over the compact torus, both for a
parameter `l = 2λ` of gap `500 n³ + 10 n⁵`; `New.Orbital.harish_chandra_degree_and_orbital` states
the two together. By `New.Orbital.exists_laurent_orbital_integral` the orbital integral times a
product of roots is a Laurent polynomial; it is identified by comparing monomials of low level
(`New.Orbital.orbital_eq_char_sub_offOrbitIntegral`, `New.Orbital.coeff_eq_zero_of_low_level`).
The formal degree, with its constant, is read off from one coefficient in this comparison. The
orbital integrals converge absolutely by `New.Orbital.integrable_dsCoeff_conj`.

Conventions: `New.HCParam.rootProd l r` is the product of `x_a - x_b` over the pairs with
`r (ε a) (ε b)` and `l b < l a`, and `New.HCParam.lowerCount l r a` counts these `b`;
`New.Orbital.alternant ε κ` is the alternant over the permutations that preserve the signs `ε`;
`New.Orbital.torusEval x` evaluates a Laurent polynomial at a point `x` of the torus.

Notions from other files:
* `New.Orbital.oppositePairs`: The finite set of pairs of indices (a,b) with ε_a = +1 and ε_b = −1.
* `New.weylDimensionPoly`: The product of `λ i - λ j` over the pairs with `λ j < λ i`, divided by
  `∏_{i < card n} i!`, for `l = 2λ`.
* `New.HCParam.formalDegree`: For signs ε and l=2λ, the reciprocal of the integral over U(diag ε) of
  the squared modulus of the matrix coefficient `l.dsCoeff`, for the compact dual measure.
* `New.HCParam.kTypeChar`: `l.compactForm.lowestKType.kTypeChar` is the character of U(n) of
  highest weight λ − ρ.
* `New.HCParam.HasGap`, `New.HCParam.HasLargeGap`: l=2λ has distinct entries ≡ n−1 mod 2, and
  |λ_i−λ_j| ≥ h whenever ε_i ≠ ε_j; `HasLargeGap A` is the gap h = 500n³+A.

## Relation to the literature

Known result: Discrete series character on the compact Cartan via orbital integrals, and formal
degree. This is done only for U(p,q), for parameters of gap 500n³+10n⁵ and for the explicit
coefficient of the lowest K-type. It gives the formal degree, and the stable sum of elliptic orbital
integrals as a multiple of the conjugate of Weyl's character of the compact form, both exact in the
compact dual measure. Source:
Harish-Chandra, Discrete series for semisimple Lie groups II: explicit determination of the
characters, Acta Math. 116 (1966), Thm 16 (with part I, Acta Math. 113 (1965), Thm 3); Knapp,
Representation Theory of Semisimple Groups (1986), Thm 12.7.
-/

namespace New.Orbital

open _root_.GRHReadable.Finset _root_.Finset _root_.AddMonoidAlgebra _root_.Equiv _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.HCParam

variable {n : Type _} [Fintype n] [DecidableEq n]

/-- For injective `κ`, a power of the product of the negative noncompact roots times the alternant
of `κ` is that power times a series `t` with `t κ = 1` whose exponents each occur in some
`alternant ε μ` with `μ - κ` in the positive root cone of `l` (`IsConeSeriesMultiple`): the series
is the alternant. -/
lemma isConeSeriesMultiple_pow_mul_alternant {ε : n → ℤˣ} (l : HCParam ε) {κ : n → ℤ}
    (hκ : κ.Injective) (N : ℕ) :
    IsConeSeriesMultiple l κ ((-l).rootProd Ne ^ N) ((-l).rootProd Ne ^ N * alternant ε κ) :=
  ⟨(alternant ε κ).coeff, coeff_mul_apply_left _ _, coeff_alternant_self ε hκ,
    fun γ hγ ↦ ⟨κ, hγ, by simp [rootCone]⟩⟩

end New.Orbital
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.MixedModel
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Mixed models and zero terms of a pair with one split space: Levi and radical laws

Let V = range l ⊕ ιV₀ ⊕ range k be a splitting of a hermitian space V over V₀
(`New.Space.Splitting`: isotropic dual frames k, l and an isometry ι, the field `i`, from V₀), and
let T be another space. The splitting induces splittings of Hom(V,T) and Hom(T,V). This file
computes, for these, the zero term and the mixed model of the representation `New.pairWeil` of the
pair.

* `New.Space.Splitting.homSource`, `New.Space.Splitting.homTarget`: the induced splittings of
  Hom(V,T) over Hom(V₀,T) and of Hom(T,V) over Hom(T,V₀).
* `New.Space.Splitting.homSlice`: the term f[x] of an adelic n' × p matrix x in the mixed model;
  `New.Space.Splitting.hasSum_theta_homSlice`: θ(f) is the sum of the θ(f[T.x⁻¹x]) over rational
  x; `New.Space.Splitting.symm_homSource_zeroTerm_eq_integral`: the integral of the terms over
  adelic x is the zero term for the splitting with k and l exchanged;
  `New.Space.Splitting.homSlice_rho`: the law of f[x] under the Heisenberg operators.
* `New.Space.Splitting.homSource_zeroTerm_pairWeil`,
  `New.Space.Splitting.homTarget_zeroTerm_pairWeil`: the zero term of ω(g,h)f, resp. ω(h,g)f, when
  gk = km.
* `New.Space.Splitting.homSlice_levi`, `New.Space.Splitting.homSlice_radicalElement`: the laws of
  f[x] under the Levi subgroup and under the radical of the stabiliser of range k.

Notions from other files:
* `New.pairWeil V T a b (g, h)`, written ω_{a,b}(g,h): the Weil representation of x ↦ h x g⁻¹ on the
  data of Hom(V,T), twisted by a(det h) b(det g)⁻¹.
* `New.Space.ϱ`: the Heisenberg operators on the data space 𝒮 of a space.
* `New.Space.Splitting.zeroTerm` (ev): the mean of f(ιy + kb) over b in 𝔸^p / E^p;
  `New.Space.Splitting.slice x f` is ev(ϱ(lx) f).

`kAdelic`, `iAdelic` and `lAdelic` are the frames in adelic coordinates; `kCoord`, `iCoord` and
`lCoord` send kb + ιw + la to b, w and a. In formulas ȷ is `WeilData.j`, ψ is `stdAddChar`, υ is the
splitting character and * is the conjugate transpose.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

noncomputable section

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.G _root_.Fintype _root_.GRHReadable.New.AutChar

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}
  {n₀ p : Type} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) (T : Space E n' s')
  (a b : AutChar E) {n₁ q : Type} [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q]
  {s₁ : n₁ → ℤˣ} {V₁ : Space E n₁ s₁}

namespace Splitting

/-! ### The induced splittings and their frames -/

/-! ### The mixed model on Hom(V,T) -/

/-- For split V and any datum f on Hom(V,T), θ(f) is the convergent sum of the θ(f[x]) over
rational n' × p matrices x, taken at the adelic matrices x_T⁻¹x (x_T the point of T), f[x] being
the term of x in the mixed model. -/
lemma hasSum_theta_homSlice (f : 𝒮 (V.hom T)) :
    HasSum (fun x : Matrix n' p E ↦
      θ (V₀.hom T) (D.homSlice T (T.x⁻¹.val * Matrix.map x toAdele) f))
      (θ (V.hom T) f) := by
  simp_rw [homSlice_eq_slice]
  exact (Equiv.curry n' p E).hasSum_iff.mp ((D.homSource T).hasSum_theta_slice f)

/-- For split V, y in Hom(V,T) and f[x] = `New.Space.Splitting.homSlice` x f:
(ϱ(y)f)[x] = ψ(½ȷ tr((yl)*ε'(2x + yk))) ϱ(yι) f[x + yk], with ε' the standard form of T. -/
lemma homSlice_rho (x : Matrix n' p (𝔸 E)) (y : Matrix n' n (𝔸 E)) (f : 𝒮 (V.hom T)) :
    D.homSlice T x (ϱ (V.hom T) (matrixToVec y) f) =
      (stdAddChar E
          (toAdele (j / 2) *
            ((y * D.lAdelic)ᴴ * stdForm E s' * (x + x + y * D.kAdelic)).trace)).val •
        ϱ (V₀.hom T) (matrixToVec (y * D.iAdelic)) (D.homSlice T (x + y * D.kAdelic) f) := by
  -- The law `isMixedLaw_slice` of the splitting `D.homSource T`, in matrix coordinates.
  simpa [adelicHeisenberg, add_assoc, kCoord, lCoord, iCoord, dualFrame, homSlice, slice,
    homSource_lAdelic, homSource_kAdelic, homSource_iAdelic, conjTranspose_kronecker, mulVec_add,
    kronecker_mulVec_eq_matrixToVec, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul] using
    (D.homSource T).isMixedLaw_slice (matrixToVec (T.x.val * x)) (matrixToVec y) f

/-! ### The Levi and radical laws -/

/-- For the unipotent element u = `New.Space.Splitting.radicalElement` c z, which fixes k:
(ω_{a,b}(u,1)f)[x] = ψ(½ tr(z x*ε′x)) ϱ(x c* ε₀) f[x], where ε′, ε₀ are the standard forms of T
and V₀ and f[x] = `New.Space.Splitting.homSlice` x f. -/
lemma homSlice_radicalElement (c : Matrix n₀ p (𝔸 E)) (z : Matrix p p (𝔸 E)) (x : Matrix n' p (𝔸 E))
    (f : 𝒮 (V.hom T)) :
    D.homSlice T x (pairWeil V T a b (D.radicalElement c z, 1) f) =
      (stdAddChar E (toAdele (2⁻¹ : E) * (z * (xᴴ * stdForm E s' * x)).trace)).val •
        ϱ (V₀.hom T) (matrixToVec (x * cᴴ * stdForm E s₀)) (D.homSlice T x f) := by
  -- The radical element does not change the zero term, so the left side is the term at `0` of
  -- `ϱ (matrixToVec y) f` for the `y` below; the law `homSlice_rho` computes it.
  obtain ⟨h_kAdelic, h_iAdelic⟩ : D.ActsOnFrame (D.radicalElement c z) (1 : GL p (𝔸 E)).val ∧
      D.iCoord * ((D.radicalElement c z).adeleMatrix * D.iAdelic) = adeleMatrix (s := s₀) 1 := by
    simpa using D.exists_eq_radicalElement_iff.1 ⟨c, z, rfl⟩
  have h_zeroTerm_radicalElt (u : 𝒮 (V.hom T)) :
      (D.homSource T).zeroTerm (pairWeil V T a b (D.radicalElement c z, 1) u) =
        (D.homSource T).zeroTerm u := by
    rw [← div_mul_cancel a (upsilonU1 ^ card p), homSource_zeroTerm_pairWeil D T
      (a / upsilonU1 ^ card p) b (D.radicalElement c z) 1 1 h_kAdelic h_iAdelic]
    simp [Prod.mk_one_one]
  let y : Matrix n' n (𝔸 E) := x * D.kCoord * (D.radicalElement c z).adeleMatrix
  have h_sourceTerm_eq :
      D.homSlice T x (pairWeil V T a b (D.radicalElement c z, 1) f) =
        D.homSlice T 0 ((V.hom T).ϱ (matrixToVec y) f) := by
    simp [y, homSlice, rho_pairWeil, h_zeroTerm_radicalElt]
  -- After the law `homSlice_rho` the two sides differ only in the value of `stdAddChar E`.
  -- The matrix of `radicalElement c z` turns its argument into a term in `c` and terms in `z`,
  -- `zᴴ`. By `stdAddChar_inv_two_mul_add_star` the value depends only on `t + star t`. The term in
  -- `c` is `j` times a self-conjugate adele and drops out of this sum; the terms in `z` and `zᴴ`
  -- are conjugate.
  set X : Matrix p p (𝔸 E) := xᴴ * (stdForm E s' * x) with hX
  have h_char : stdAddChar E (toAdele (j / 2) *
        ((y * D.lAdelic)ᴴ * stdForm E s' * (0 + 0 + y * D.kAdelic)).trace) =
      stdAddChar E (toAdele (2⁻¹ : E) * (z * X).trace) := by
    rw [← stdAddChar_inv_two_mul_add_star, eq_comm, ← stdAddChar_inv_two_mul_add_star]
    congr 1
    simp [y, radicalElement, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, hX, ← trace_conjTranspose, trace_mul_comm cᴴ, (stdForm E _).trace_mul_comm,
      z.trace_mul_comm]
    grind
  rw [h_sourceTerm_eq, homSlice_rho, h_char]
  simp [y, radicalElement, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, ← hX]

end Splitting

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeTransfer
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.CharUnramifiedAt end GRHReadable.New.CharUnramifiedAt
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke polynomials pass through a theta lift

Let `w` be a split place of norm q, let S and T be hermitian spaces of ranks n and n + k, and let
the characters `a`, `b` be unramified at `w`. On the vacuum at `w` of the Weil representation
`New.pairWeil S T a b`, the Hecke operators of S and of T count subspaces of the kernels of an
integral matrix and of its transpose modulo `w`. By the q-binomial theorem the Hecke polynomial for
T at `w` is then the rescaled polynomial for S at w̄ times ∏_{l<k}(1 − q^l X), which is
`New.SiegelWeil.qPochhammer q k X`. This identity passes to theta lifts.

## Main definitions and results

* `New.AutChar.frobValue`: the complex number `χ(ϖ_w) q_w^(N/2)`, with
  `χ = New.AutChar.spaceChar a N` and `N = Fintype.card n`.
* `New.SiegelWeil.heckePolyOp_pairWeilTarget`: the identity on the vacuum.
  `New.SiegelWeil.hecke_transfer_of_equivariant` is its image under an equivariant linear map.
* `New.SiegelWeil.hecke_transfer_of_pairing`, `New.SiegelWeil.lift_swap_heckePolyOp`: the transfer
  through an equivariant bilinear map and through the transposed theta lift.
* `New.SiegelWeil.hasHeckePolynomial_of_pairing`, `New.SiegelWeil.hasHeckePolynomial_formLift`: the
  Hecke polynomial of a lift.
* `New.SiegelWeil.hasHeckePolynomial_qPochhammer`: the Hecke polynomial of a fixed vector.

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.
* `New.ofSplitPlace`: the map GL_n(E_w) → G_f, g ↦ the unitary element that is g at w and 1 off w,
  w̄.
* `New.LocField`: the completion E_w of E at the finite place w.

## Relation to the literature

Known result: the unramified theta correspondence for GL_n, stated for operators. Compare R. Howe,
θ-series and invariant theory, Corvallis 1979; S. Rallis, Langlands' functoriality and the Weil
representation, Amer. J. Math. 104 (1982); S. Kudla, On the local theta-correspondence, Invent.
Math. 83 (1986).
-/

/-!
## The value at a uniformiser of the character attached to a character of [U(1)]

In this section, `a` is a character of `[U(1)]` (`New.AutChar`), `n` is a finite index type of
cardinality `N`, and `w` is a finite place.
-/

/-!
## Transfer of Hecke polynomials through the Weil representation

The Hecke polynomial `New.heckePolyOp π hw X` is the operator ∑_i (−X)^i q^(i choose 2) T_{w,i};
`New.heckePolyCoeff X U` = (−X)^i q^(i choose 2) for a subspace U of dimension i, and
`New.basicCosetRep U` is a coset representative in T_{w,i} with kernel U mod w.

Here `hw` is a proof that w is split.

`New.pairWeil S T a b` is the Weil representation of U(S) × U(T) twisted by the characters a, b; a
vacuum at w is a datum fixed by `projOn {w}`, the averaging operator over integral vectors at w and
w̄; K_w = `New.maxCompactAt n w` is the part above w and w̄ of the maximal compact subgroup.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.HeckeChar _root_.Valued _root_.GRHReadable.New.Space _root_.GRHReadable.New.G _root_.GRHReadable.New.CharUnramifiedAt
open _root_.Finset hiding card
open _root_.GRHReadable.Finset

section Transfer

variable {E n m W Z : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {w : FinPlace E} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {π : Representation ℂ (Gf E n) W} {a b : AutChar E} {k : ℕ}

/-! ### Hecke polynomials as sums over subspaces of the residue space -/

/-! ### The Hecke polynomial of a character -/

/-- Let w be a split place of norm q, and let ρ be a character of [U(1)] whose base change
x ↦ ρ(x/x̄) is unramified at w. A vector v on which the finite adelic unitary group of rank n acts
by g ↦ ρ(det g) is spherical at w, and the Hecke polynomial acts on it by ∏_{l<n}(1 − q^l cX), where
c is the value of the base change of ρ at the uniformiser of w. In rank one this is 1 − cX. -/
lemma SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det (hw : w.IsSplit) {s : n → ℤˣ}
    {ρ : AutChar E} (hρ : CharUnramifiedAt ρ.baseChange.finPart w) {v : W}
    (hv : ∀ g : Gf E n, π g v = (ρ.val (detFin s g) : ℂ) • v) :
    HasHeckePolynomial π hw
      (fun X : ℂ ↦ qPochhammer w.q (card n) (ρ.baseChange.atUniformizer w * X)) v := by
  -- The coset representative of `U` scales `v` by `c ^ dim U`, so the Hecke polynomial at `X` acts
  -- by the sum of its coefficients at `c * X`, which the `q`-binomial theorem evaluates.
  set c : ℂ := ρ.baseChange.atUniformizer w
  have h_sph : v ∈ sphericalAt π w := fun k ↦ by
    simp [hv, hρ.det_maxCompactAt_eq_one hw k.property]
  have h_rep (U : Submodule (ResField w) (n → ResField w)) :
      (ρ.val (detFin s (ofSplitPlace hw (transposeGL (basicCosetRep U)))) : ℂ) =
        c ^ Module.finrank (ResField w) U := by
    -- The determinant of the representative has order `dim U` at `w`.
    obtain ⟨⟨-, -, h_det⟩, -⟩ := basicCosetRep_mem_and_residueKer_eq U
    rw [detFin_of_mem_supportedOn, detOn_eq_prod, prod_singleton,
      ← AutChar.baseChange_apply_coe_toFun,
      hρ.apply_locFullIdele]
    · simp [h_det, c]
    · simp [hw]
    · simp
  have h_coeff (X : ℂ) (U : Submodule (ResField w) (n → ResField w)) :
      heckePolyCoeff X U * c ^ Module.finrank (ResField w) U = heckePolyCoeff (c * X) U := by
    rw [heckePolyCoeff, heckePolyCoeff, ← mul_neg, mul_pow]
    ring
  refine ⟨h_sph, fun X ↦ ?_⟩
  have h_binom :
      ∑ U : Submodule (ResField w) (n → ResField w), heckePolyCoeff (c * X) U =
        qPochhammer w.q (card n) (c * X) := by
    simpa [card_ResField] using q_binomial_submodule n (ResField w) ⊤ (c * X)
  calc heckePolyOp π hw X v
      = ∑ U : Submodule (ResField w) (n → ResField w),
          heckePolyCoeff X U • π (ofSplitPlace hw (transposeGL (basicCosetRep U))) v :=
        (heckePolyOp_eq_sum hw h_sph X).left
    _ = ∑ U : Submodule (ResField w) (n → ResField w), heckePolyCoeff (c * X) U • v := by
        simp only [hv, h_rep, smul_smul, h_coeff]
    _ = qPochhammer w.q (card n) (c * X) • v := by rw [← sum_smul, h_binom]

/-- At a split place w of norm q, a vector fixed by the finite adelic unitary group of rank n is
spherical, and the Hecke polynomial acts on it by ∏_{l<n}(1 − q^l X). -/
lemma SiegelWeil.hasHeckePolynomial_qPochhammer (hw : w.IsSplit) {v : W}
    (hv : ∀ g : Gf E n, π g v = v) :
    HasHeckePolynomial π hw (qPochhammer w.q (card n)) v := by
  simpa [atUniformizer] using
    hasHeckePolynomial_of_apply_eq_smul_det hw (ρ := 1) (s := 1) (fun u _ ↦ by simp)
      (by simpa using hv)

end Transfer

/-! ### A maximum principle -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Formula.LagrangianZeroTerms
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
namespace GRHReadable.New.SiegelWeil.CompleteSplitting end GRHReadable.New.SiegelWeil.CompleteSplitting
namespace GRHReadable.New.SiegelWeil.Lagrangian end GRHReadable.New.SiegelWeil.Lagrangian
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lagrangians, zero terms of the Weil representation and vanishing of dominated functionals

Let `S` and `T` be hermitian spaces. The two unitary groups act by `New.SiegelWeil.splitWeil S T` on
the function space of `Hom(S, T)`. The file defines complete splittings of `S`, Lagrangians and the
zero term of a Lagrangian: the mean of `θ (ϱ z f)` over the maps `z : S → T` vanishing on it, adelic
modulo rational, where `ϱ z` is the Heisenberg translation by `z`. It computes the norm of the zero
term `P.lagrangian.zeroTerm T` of a splitting `P` under the parabolic, and bounds it along the
normalised torus of a second splitting. It then shows, by the Hecke maximum principle, that a
continuous invariant functional vanishes if it is dominated by the norms of the zero terms of the
vacuum and `rank T > rank S > 0`.

## Main definitions and results

* `New.SiegelWeil.CompleteSplitting S p`: splittings of `S` into `p` hyperbolic planes;
  `New.SiegelWeil.Lagrangian S`: Lagrangians. Every Lagrangian comes from a splitting
  (`New.SiegelWeil.Lagrangian.exists_completeSplitting`), and one is chosen for each
  (`New.SiegelWeil.Lagrangian.chosenSplitting`).
* `New.SiegelWeil.mixedValue`, `New.SiegelWeil.Lagrangian.zeroTerm`: the value `f[x]` in the model
  of a splitting, and the zero term `f[0]` of a Lagrangian, which depends on the Lagrangian only
  (`New.SiegelWeil.zeroTerm_lagrangian_eq_theta`).
* `New.SiegelWeil.theta_normalisedTorus_le`: if `rank T > rank S`, an integrable bound for theta,
  uniform along the torus `New.SiegelWeil.normalisedTorus`.
* `New.SiegelWeil.norm_zeroTerm_parabolic_mul`: an element `g` with `g k = k a` multiplies the norm
  of the zero term by `√|det a| ^ rank T`.
* `New.SiegelWeil.exists_zeroTerm_normalisedTorus_le`: an upper bound, along the normalised torus
  `New.SiegelWeil.normalisedTorus T P x`, for the zero term of a second splitting.
* `New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm`: let `S` have even positive rank less than that of
  `T`, with summable zero terms. A continuous functional `ℓ` that is invariant under the group of
  `T` and is dominated, up to an additive constant, by the sum of the norms of the zero terms of the
  translated vacuum is zero.

Notions from other files:
* `New.pairWeil`: the representation `(g, h) ↦ a (det h) b (det g)⁻¹ ω (x ↦ h x g⁻¹)` of the product
  of the two adelic unitary groups on the function space of `Hom(S, T)`.
* `New.Space.Splitting.homSource`, `New.Space.Splitting.homSlice`: the splitting of `Hom(S, T)` over
  `Hom(S₁, T)` induced by a splitting of `S` over `S₁`, and the term `f ↦ f[x]` of its mixed model
  at an adelic matrix `x`.
* `New.Space.schrodingerOp`: the operator on `𝒮 V` attached to a function `Ψ` above a set of split
  places; the indicator `New.boxIndicator` gives the projection `New.Space.projOn` on the vacua
  there.

## Relation to the literature

Known; see `Lib.SiegelWeil.Formula.WeilRange` for sources.
-/

noncomputable section

/-!
## Splittings, Lagrangians and zero terms

A splitting `D : S.Splitting S₁ p` consists of dual isotropic frames `D.k`, `D.l` and an isometry
`D.i` from `S₁` to their complement; `θ _` on the space of rank zero turns a vector into a number.
-/

section Lagrangians

namespace New.SiegelWeil

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Filling _root_.Subsingleton _root_.GRHReadable.New.Core _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

variable {E n m n₁ r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : m → ℤˣ} {s₁ : n₁ → ℤˣ} (S : Space E n s) {S₁ : Space E n₁ s₁} (T : Space E m t)
  (p : Type) [Fintype p] [DecidableEq p]

variable {S p} (D₁ : S.Splitting S₁ r) {A : Matrix n r E}

attribute [scoped simp] homSlice_zero

variable (P : CompleteSplitting S p) (L : Lagrangian S) (γ : U S.J) (x : p → ℕ)

open _root_.GRHReadable.New.SiegelWeil.Lagrangian _root_.GRHReadable.New.SiegelWeil.CompleteSplitting

attribute [local simp↓] _root_.GRHReadable.New.SiegelWeil.forall_colSpan_dot_eq_zero_iff
/-- For a rational isometry `γ` of `S`, the zero term on `Hom(S, T)` of the splitting without planes
given by `γ` is the Weil operator of `(γ⁻¹, 1)`, where `S.ratEmbed` embeds the rational points. -/
lemma zeroTerm_isometrySplitting (f : 𝒮 (S.hom T)) :
    ((isometrySplitting γ).homSource T).zeroTerm f = splitWeil S T (S.ratEmbed γ⁻¹, 1) f := by
  -- A rational point acts by a change of variables, and the mean in `zeroTerm` is over a point.
  have h_iCoord : (isometrySplitting γ).iCoord = (S.ratEmbed γ⁻¹).adeleMatrix := by
    rw [map_inv, G.adeleMatrix_inv, iCoord,
      show (isometrySplitting γ).iAdelic = (S.ratEmbed γ).adeleMatrix from rfl]
  ext y
  rw [Splitting.zeroTerm_apply, pairWeil_of_mem_Gamma S T _ _ (by simp [Γ]) (one_mem _),
    homSource_iAdelic, h_iCoord, eq_zero (kAdelic _)]
  simp

/-- Let `P` be a complete splitting of `S` with frame `k` and `γ` a rational isometry. The zero term
along the Lagrangian spanned by `γ k`, that of the splitting `P` moved by `γ`, is the zero term
along the Lagrangian of `P` taken after the Weil operator of `(γ⁻¹, 1)`. -/
lemma zeroTerm_lagrangian_isometrySplitting_comp (f : 𝒮 (S.hom T)) :
    (lagrangian ((isometrySplitting γ).comp P)).zeroTerm T f =
      P.lagrangian.zeroTerm T (splitWeil S T (S.ratEmbed γ⁻¹, 1) f) := by
  rw [zeroTerm_lagrangian_eq_theta, zeroTerm_homSource_comp, zeroTerm_lagrangian_eq_theta,
    ← zeroTerm_isometrySplitting]

/-- The theta function in the Schrödinger model of `P`: `θ (splitWeil S T (1, h) f)` is the sum of
the slices `f[h⁻¹ ξ]` over the rational matrices `ξ`, which `T.x⁻¹` puts in standard coordinates. -/
lemma hasSum_mixedValue_theta_splitWeil (h : G E t) (f : 𝒮 (S.hom T)) :
    HasSum (fun ξ : Matrix m p E ↦ mixedValue T P (h⁻¹.adeleMatrix * (T.x⁻¹.val * ξ.map toAdele)) f)
      (θ (S.hom T) (splitWeil S T (1, h) f)) := by
  simp only [← mixedValue_splitWeil]
  exact P.hasSum_theta_homSlice T _

/-- The normalising factor of `normalisedTorus T P x` cancels `√|det δ| ^ rank T` for
`δ = New.Core.dyadicDiag x`: the value at `y` of the image of `f` has the norm of `f[y δ]`. -/
lemma norm_mixedValue_normalisedTorus (y : Matrix m p (𝔸 E)) (f : 𝒮 (S.hom T)) :
    ‖mixedValue T P y (normalisedTorus T P x f)‖ =
      ‖mixedValue T P (y * (dyadicDiag fun i : p ↦ x i : GL p (𝔸 E)).val) f‖ := by
  simp [normalisedTorus, mixedValue_splitWeil_levi, ideleAbs_det_dyadicDiag_natCast,
    Real.sqrt_sq_eq_abs, Circle.norm_coe, field]

/-- Let `P` be a complete splitting of `S` into `p` planes and let the rank of `T` exceed `2 p`.
There is a measurable function `N` on the group of `T`, with finite integral for `T.quotMeasure`
(the measure that computes integrals over the quotient by the rational points), such that the theta
functional `θ` satisfies `‖θ (splitWeil S T (1, h) (A x f))‖ ≤ N h * ‖f‖` for all `h`, `f` and
`x : p → ℕ`, where `A x = normalisedTorus T P x`. At `x = 0` this is the convergence of the theta
integral in the Siegel–Weil formula; the bound is uniform in the torus element.

Compare Weil's convergence criterion for the theta integral of a unitary dual pair; the hypothesis
here, that `T` has rank above `2 p`, is stronger than Weil's condition on the Witt index of `T`. -/
lemma theta_normalisedTorus_le (hm : 2 * card p < card m) :
    ∃ N : G E t → ℝ≥0∞,
      Measurable N ∧
      ∫⁻ h : G E t, N h ∂T.quotMeasure ≠ ⊤ ∧
      ∀ (h : G E t) (x : p → ℕ) (f : 𝒮 (S.hom T)),
        ‖θ (S.hom T) (splitWeil S T (1, h) (normalisedTorus T P x f))‖ₑ ≤ N h * ‖f‖ₑ := by
  -- Expand `θ` as a sum over rational matrices `ξ`. The term of `ξ` is read at `pt ξ = h⁻¹ ξ δ`
  -- with `δ = dyadicDiag x`, so `exists_tsum_slice_le` bounds the sum by `M * ‖f‖` times the
  -- number of `ξ` with `pt ξ` in a compact set `Ω`. For these, `h⁻¹ ξ` lies in a compact set `B`
  -- independent of `x`.
  obtain ⟨Ω, hΩ, M, hM⟩ :
      ∃ Ω : Set (m × p → 𝔸 E), IsCompact Ω ∧ ∃ M : NNReal,
        ∀ {ι : Type} [AddGroup ι] (φ : ι →+ m × p → 𝔸 E) (f : 𝒮 (S.hom T)),
          ∑' ξ : ι, ‖(P.homSource T).slice (φ ξ) f‖ₑ ≤ (φ ⁻¹' Ω).encard * M * ‖f‖ₑ :=
    (P.homSource T).exists_tsum_slice_le
  let B : Set (Matrix m p (𝔸 E)) := (fun (a, (c : Matrix p p (𝔸 E))) ↦ vecToMatrix a * c) ''
    Ω ×ˢ (Metric.closedBall 0 1 ×ˢ Ô E : Set (𝔸 E)).matrix
  have hB : IsCompact B :=
    (hΩ.prod isCompact_closedBall_prod_integral.matrix).image (by fun_prop [vecToMatrix])
  let near (h : G E t) : Set (Matrix m p E) :=
    {ξ | (T.toRatCoords h).val⁻¹.val * ξ.map toAdele ∈ B}
  have meas_mem (ξ : Matrix m p E) : MeasurableSet {h : G E t | ξ ∈ near h} :=
    (hB.isClosed.preimage_of_continuous
      (f := fun h : G E t ↦ T.x.val * (h⁻¹.adeleMatrix * T.x⁻¹.val) * ξ.map toAdele)).measurableSet
  have meas : Measurable fun h : G E t ↦ ((near h).encard : ℝ≥0∞) :=
    .comp .of_discrete (measurable_encard.comp (measurable_pi_iff.2 fun ξ ↦ (meas_mem ξ).mem))
  refine ⟨fun h ↦ (near h).encard * (‖θ ((stdSpace E Empty).hom T)‖ₑ * M), meas.mul_const _, ?_,
    fun h x f ↦ ?_⟩
  · -- The count has a finite integral by reduction theory; here the rank condition is used.
    rw [lintegral_mul_const _ meas]
    exact mul_ne_top (T.lintegral_encard_ne_top hB fun _ ↦ hm) coe_ne_top
  let δ : GL p (𝔸 E) := dyadicDiag (x ·)
  let pt : Matrix m p E →+ m × p → 𝔸 E :=
    .mk' (fun ξ ↦ matrixToVec ((T.toRatCoords h).val⁻¹.val * ξ.map toAdele * δ.val))
      (by simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul])
  -- The inverse of `δ` lies in the unit box.
  have preimage_sub : pt ⁻¹' Ω ⊆ near h :=
    fun ξ hξ ↦ ⟨(pt ξ, δ⁻¹.val), ⟨hξ, dyadicDiag_inv_mem x⟩, by simp [pt]⟩
  have term_eq (ξ : Matrix m p E) :
      ‖mixedValue T P (h⁻¹.adeleMatrix * (T.x⁻¹.val * ξ.map toAdele)) (normalisedTorus T P x f)‖ₑ =
        ‖θ ((stdSpace E Empty).hom T) ((P.homSource T).slice (pt ξ) f)‖ₑ := by
    have h_point : h⁻¹.adeleMatrix * (T.x⁻¹.val * ξ.map toAdele) * δ.val =
        T.x⁻¹.val * ((T.toRatCoords h).val⁻¹.val * ξ.map toAdele * δ.val) := by
      simp [toRatCoords, G.adeleMatrix, ← Matrix.mul_assoc]
    rw [← ofReal_norm, norm_mixedValue_normalisedTorus, ofReal_norm, h_point, mixedValue,
      ContinuousLinearMap.comp_apply, homSlice_eq_slice, AddMonoidHom.mk'_apply]
  calc _ ≤ ∑' ξ, ‖θ ((stdSpace E Empty).hom T) ((P.homSource T).slice (pt ξ) f)‖ₑ := by
        grw [← (hasSum_mixedValue_theta_splitWeil T P h _).tsum_eq, enorm_tsum_le_tsum_enorm]
        exact (tsum_congr term_eq).le
    _ ≤ ‖θ ((stdSpace E Empty).hom T)‖ₑ * ((pt ⁻¹' Ω).encard * M * ‖f‖ₑ) := by
        grw [← hM pt, ← ENNReal.tsum_mul_left, ← ContinuousLinearMap.le_opENorm]
    _ ≤ (near h).encard * (‖θ ((stdSpace E Empty).hom T)‖ₑ * M) * ‖f‖ₑ := by
        grw [Set.encard_mono preimage_sub]
        exact le_of_eq (by ring)

end New.SiegelWeil

end Lagrangians

/-!
## Size of the zero term under the parabolic and along the torus

The tool is the Iwasawa decomposition. `P.kAdelic` is the frame `k` in adelic coordinates,
`New.Core.dyadicDiag x` is the diagonal matrix with `2 ^ x i` at the infinite places and `1` at the
finite ones, and `New.Core.numInfPlaces E` is the number of infinite places.
-/

namespace New.SiegelWeil

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.Core _root_.Real _root_.ContinuousLinearMap _root_.GRHReadable.New.G _root_.Subsingleton

variable {E n m p r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {P : CompleteSplitting S p}
  (P' : CompleteSplitting S r)

variable (T P)

/-- The zero term along the Lagrangian of a complete splitting `P` of `S` does not vanish on any
translate of the vacuum vector `vacElem` of `Hom(S, T)` by an element `g` of the group of `S`. -/
lemma norm_zeroTerm_vacElem_pos (g : G E s) :
    0 < ‖P.lagrangian.zeroTerm T (splitWeil S T (g, 1) (vacElem (S.hom T)))‖ := by
  -- Up to a character this is the zero term of the splitting `P.homSource T` of `S.hom T`; only
  -- that splitting and the image of `g` matter.
  suffices (P.homSource T).zeroTerm ((S.hom T).ω (onHom (g, 1)) (S.hom T).vacElem) 0 ≠ 0 by
    simpa [zeroTerm_lagrangian_eq_theta, pairWeil]
  generalize P.homSource T = D, onHom (g, 1) (s' := t) = g
  -- The zero term is the slice at `0`, where the character and the Gaussian take the value `1`.
  obtain ⟨c, z, γ, hc_ne : c ≠ 0, -, h_slice⟩ := D.exists_slice_omega_vacElem_of_isEmpty g
  have h_zero : D.zeroTerm ((S.hom T).ω g (S.hom T).vacElem) =
      c • ((stdSpace E Empty).hom T).vacElem := by
    simpa [slice_zero, vacuumFn] using h_slice 0
  have h_vac : ((stdSpace E Empty).hom T).vacElem 0 = 1 := by
    simp [vacElem_apply_eq_prod_lineTheta (h := fun _ ↦ Subsingleton.elim _ _), Fintype.prod_empty]
  simpa [h_zero, h_vac] using hc_ne

/-- Let `P` and `P'` be complete splittings of `S` into `p` and `r` planes, with frames `k` and
`k'`. Let `Z` be an adelic `r × n` matrix with `Z k' = 1`, and let `K` be a compact set in the group
of `S`. Let `normalisedTorus T P x` be the normalised action of the Levi element `δ(x)` of `P`
(`δ = New.Core.dyadicDiag`). There is a constant `R` such that, for all `g ∈ K`, all `x`, `u` in
`ℕ ^ p` with `Z g k δ(x) = Z g k δ(u)` and all `f`, the zero term along the Lagrangian of `P'` of
`splitWeil S T (g, 1) (normalisedTorus T P x f)` has norm at most
`R * ‖f‖ * 2 ^ (d * (∑ u - ∑ x) * card m)`. Here `d` is the number of infinite places and `card m`
is the rank of `T`. `splitWeil` is the Weil representation of the pair `(S, T)` on test functions on
`Hom(S, T)`. The zero term along `L` sends `f` to the mean of `θ (ϱ z f)` over the maps `z : S → T`
vanishing on `L`, adelic modulo rational. -/
lemma exists_zeroTerm_normalisedTorus_le {K : Set (G E s)} (Z : Matrix r n (𝔸 E))
    (hZ : Z * P'.kAdelic = 1) (hK : IsCompact K) :
    ∃ R : NNReal, ∀ g ∈ K, ∀ x u : p → ℕ,
      Z * g.adeleMatrix * P.kAdelic * (dyadicDiag fun i : p ↦ x i : GL p (𝔸 E)).val =
        Z * g.adeleMatrix * P.kAdelic * (dyadicDiag fun i : p ↦ u i : GL p (𝔸 E)).val →
      ∀ f : 𝒮 (S.hom T),
        ‖P'.lagrangian.zeroTerm T (splitWeil S T (g, 1) (normalisedTorus T P x f))‖ ≤
          R * ‖f‖ * ((2 ^ Core.numInfPlaces E) ^ (∑ i : p, u i - ∑ i : p, x i : ℤ)) ^ card m := by
  -- Write `g · levi (dyadicDiag x) · κ · k' = k' a` by Iwasawa. Then `det a / det (dyadicDiag u)`
  -- is the determinant of a block matrix that stays in a compact set, and
  -- `norm_zeroTerm_parabolic_mul` moves `a` out.
  let blockDet : G E s × G E s × Matrix p p (𝔸 E) × Matrix p p (𝔸 E) → 𝔸 E := fun (g, κ, b, c) ↦
    (fromBlocks (Z * g.adeleMatrix * (P.lAdelic * cᴴ * P.lCoord) * κ.adeleMatrix * P'.kAdelic)
      (Z * g.adeleMatrix * P.kAdelic) (-P.kCoord * κ.adeleMatrix * P'.kAdelic) b).det
  let box : Set (Matrix p p (𝔸 E)) := Set.matrix (Metric.closedBall 0 1 ×ˢ Ô E)
  have h_box : IsCompact box := isCompact_closedBall_prod_integral.matrix
  obtain ⟨R₁, hR₁⟩ := exists_ideleAbs_le_of_isCompact
    ((hK.prod (isCompact_maxCompact.prod (h_box.prod h_box))).image_of_continuous blockDet)
  -- The maximal compact subgroup acts by operators of bounded norm.
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℝ, ∀ k ∈ (maxCompact E s : Set (G E s)) ×ˢ
      (maxCompact E t : Set (G E t)), ‖splitWeil S T k‖ ≤ R₂ :=
    (pairThetaKer ..).exists_norm_le_of_isCompact (isCompact_maxCompact.prod isCompact_maxCompact)
  refine ⟨(√R₁ ^ card m * (‖P'.lagrangian.zeroTerm T‖ * R₂)).toNNReal, fun g hg x u hu f ↦ ?_⟩
  let δx : GL p (𝔸 E) := dyadicDiag (x ·)
  let δu : GL p (𝔸 E) := dyadicDiag (u ·)
  obtain ⟨κ, hκ, a, -, ha, -⟩ := P'.iwasawa (g * P.levi (δx, 1)) (wt := 0)
  -- Multiply `ha` by `Z` to read off `a`, which is the Schur complement of the lower right block.
  have h_schur : a.val = Z * g.adeleMatrix * (P.lAdelic * δx⁻¹.valᴴ * P.lCoord) * κ.adeleMatrix *
    P'.kAdelic +
      Z * g.adeleMatrix * P.kAdelic * δu.val * P.kCoord * κ.adeleMatrix * P'.kAdelic := by
    rw [← Matrix.one_mul a.val, ← hZ, Matrix.mul_assoc, ← ha]
    simp [δx, δu, ← hu, Splitting.levi, add_comm, Matrix.mul_add, Matrix.add_mul,
      eq_zero iAdelic, ← Matrix.mul_assoc]
  have h_mem : (δu.det⁻¹ * a.det).val ∈ blockDet '' K ×ˢ maxCompact E s ×ˢ box ×ˢ box :=
    ⟨(g, κ, δu⁻¹.val, δx⁻¹.val), ⟨hg, hκ, dyadicDiag_inv_mem u, dyadicDiag_inv_mem x⟩,
      by simp [blockDet, h_schur, det_fromBlocks₂₂ .., ← Matrix.mul_assoc]⟩
  have sqrt_a : √(ideleAbs a.det) ≤ (2 ^ Core.numInfPlaces E) ^ (∑ i, u i) * √R₁ := by
    rw [← mul_inv_cancel_left δu.det a.det, map_mul, sqrt_mul' _ ideleAbs_nonneg_and_ne_zero.1,
      ideleAbs_det_dyadicDiag_natCast u, sqrt_sq (by positivity)]
    grw [hR₁ _ h_mem]
  -- Clear the normalising factor of `normalisedTorus`, which accounts for `∑ i, x i`.
  have h_norm : ‖P'.lagrangian.zeroTerm T (splitWeil S T (g, 1) (normalisedTorus T P x f))‖ =
      (((2 ^ Core.numInfPlaces E : ℝ) ^ ∑ i, x i) ^ card m)⁻¹ *
        ‖P'.lagrangian.zeroTerm T (splitWeil S T (g * P.levi (δx, 1), 1) f)‖ := by
    simp [δx, normalisedTorus, rep_apply_apply]
  suffices h_unscaled : ‖P'.lagrangian.zeroTerm T (splitWeil S T (g * P.levi (δx, 1), 1) f)‖ ≤
      √R₁ ^ card m * (‖P'.lagrangian.zeroTerm T‖ * R₂) * ‖f‖ *
        ((2 ^ Core.numInfPlaces E) ^ ∑ i, u i) ^ card m by
    grw [h_norm, h_unscaled, zpow_natCast_sub_natCast₀ (by positivity), div_pow, ← le_coe_toNNReal]
    exact le_of_eq (by ring)
  calc _ = √(ideleAbs a.det) ^ card m * ‖P'.lagrangian.zeroTerm T (splitWeil S T (κ⁻¹, 1) f)‖ := by
        rw [← norm_zeroTerm_parabolic_mul ha, mul_inv_cancel_right]
    _ ≤ ((2 ^ Core.numInfPlaces E) ^ (∑ i, u i) * √R₁) ^ card m *
          (‖P'.lagrangian.zeroTerm T‖ * (R₂ * ‖f‖)) := by
        grw [sqrt_a, le_opNorm, le_opNorm, hR₂ (κ⁻¹, 1) ⟨inv_mem hκ, one_mem _⟩]
    _ = _ := by ring

end New.SiegelWeil

/-!
## Vanishing of functionals dominated by vacuum zero terms

At a split place `w` and for `φ` fixed by the projection on the vacua at `w`, the Hecke transfer
`New.SiegelWeil.hecke_transfer_of_equivariant` writes `g ↦ λ * ℓ (splitWeil S T (g, 1) φ)`, for a
scalar `λ`, in norm as a weighted sum of translates. The total weight is less than `‖λ‖`, the sum of
the norms of the zero terms of the vacuum is a supersolution, and the maximum principle
`New.SiegelWeil.maximum_principle` applies.
-/

section CuspidalVanishing

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.Fintype _root_.ComplexOrder _root_.GRHReadable.New _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.HeckeChar _root_.GRHReadable.New.SiegelWeil.Lagrangian _root_.GRHReadable.New.G _root_.Complex

section SplitPlace

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {w : FinPlace E}

/-- Let `w` be a split place (one that differs from its conjugate), `L` a Lagrangian of `S`, and `g`
in the group of `S`, which acts by the Weil representation `splitWeil S T (·, 1)`. For a subspace
`U` of `𝔽_w ^ n`, `transferPoint s hw U` is the element of the group of `S`, supported above `w`, by
which the summand of `U` in the Hecke operator at `w` translates. The zero terms along `L` of the
vacuum translated by `g * transferPoint s hw U`, multiplied by
`(υ.atUniformizer w ^ card m) ^ dim U`, are nonnegative real multiples of one complex number `v`.
Here the zero term is the mean of `θ (ϱ z f)` over maps `z : S → T` vanishing on `L`, adelic modulo
rational, and `υ.atUniformizer w` is the value of the splitting character at a uniformiser of
`w`. -/
lemma New.SiegelWeil.exists_zeroTerm_transferPoint_eq (hw : w.IsSplit) (L : Lagrangian S)
    (g : G E s) :
    ∃ (v : ℂ) (r : Submodule (ResField w) (n → ResField w) → ℝ),
      ∀ U : Submodule (ResField w) (n → ResField w), 0 ≤ r U ∧
        (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U *
          L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T))) =
        r U * v := by
  -- The vacuum is fixed by `schrodingerOp {w} boxIndicator`. The point of `U` moves that function
  -- and gives a character, whose unitary part cancels the power of `υ.atUniformizer w`; then
  -- `exists_zeroTerm_omega_schrodingerOp_eq_smul` applies.
  have h_disj : Set.IsConjDisjoint {w} := by simp [hw]
  obtain ⟨⟨d, P⟩, rfl : P.lagrangian = L⟩ := L.completeSplitting
  obtain ⟨v, hv⟩ : ∃ v : 𝒮 ((stdSpace E Empty).hom T),
      ∀ (Ψ : (m × n → 𝔸f E) → ℂ) [IsSchwartzBruhat {w} Ψ], 0 ≤ Ψ → ∃ r : ℝ, 0 ≤ r ∧
        (P.homSource T).zeroTerm ((S.hom T).ω (G.onHom (g, 1))
          ((S.hom T).schrodingerOp {w} Ψ (vacElem (S.hom T)))) = (r : ℂ) • v :=
    exists_zeroTerm_omega_schrodingerOp_eq_smul (P.homSource T) h_disj _ _
  suffices h_term : ∀ U : Submodule (ResField w) (n → ResField w), ∃ r : ℝ, 0 ≤ r ∧
      (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U *
        P.lagrangian.zeroTerm T
          (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T))) = r * θ _ v from
    ⟨θ _ v, Classical.skolem.1 h_term⟩
  intro U
  -- The image of the point of `U` in the group of `Hom(S, T)` is a finite element `κ` above `w`.
  let κ : Gf E (m × n) := (G.onHom (transferPoint s hw U, (1 : G E t))).2
  let δ : (𝔸 E)ˣ := detOn {w} κ.val
  have hκ : G.onHom (transferPoint s hw U, (1 : G E t)) = (1, κ) := onHom_fin _ 1
  have hκ_supp : κ ∈ Gf.supportedOn (m × n) {w} := by simp [κ, transferPoint]
  let Ψ (x : m × n → 𝔸f E) : ℂ := boxIndicator (m × n) {w} (↑κ⁻¹ *ᵥ x)
  have h_vac : (S.hom T).ω (1, κ) (vacElem (S.hom T)) =
      starRingEnd ℂ (chiAdelic δ) • (S.hom T).schrodingerOp {w} Ψ (vacElem (S.hom T)) := by
    rw [← (S.hom T).omega_schrodingerOp_of_mem_supportedOn h_disj hκ_supp,
      schrodingerOp_boxIndicator h_disj, projOn_vacElem]
  obtain ⟨ρ, hρ, h_term⟩ := hv Ψ fun x ↦ by simp [Ψ, boxIndicator, ite_nonneg]
  have h_char : pairChar (1 * upsilonU1 ^ (Fintype.card n / 2)) 1
      (g * transferPoint s hw U, (1 : G E t)) = 1 := by simp [pairChar]
  have cancel : (υ.val δ : ℂ) =
      (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U := by
    -- `υ` is unramified at `w`, and the determinant of `basicCosetRep U` has order `dim U`.
    obtain ⟨⟨-, h_order⟩, -⟩ := basicCosetRep_mem_and_residueKer_eq U
    simp [δ, κ, transferPoint, ← coe_singleton, detOn_eq_prod, det_kronecker, h_order,
      (charUnramifiedAt_upsilon _).apply_locFullIdele, atUniformizer, finPart, _root_.zpow_mul]
  have h_chi : (υ.val δ : ℂ) * starRingEnd ℂ (chiAdelic δ) = (√(ideleAbs δ))⁻¹ := by
    simp [chiAdelic, ← Circle.coe_inv_eq_conj]
  refine ⟨(√(ideleAbs δ))⁻¹ * ρ, by positivity, ?_⟩
  have h_translate : splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T)) =
      (S.hom T).ω (G.onHom (g, 1)) ((S.hom T).ω (1, κ) (vacElem (S.hom T))) := by
    rw [pairWeil_apply, h_char, one_smul, ← Prod.mk_one_mul_mk_one, map_mul, ← rep_apply_apply, hκ]
  calc _ = (υ.val δ : ℂ) * (starRingEnd ℂ (chiAdelic δ) * (ρ * θ _ v)) := by
        simp only [cancel, zeroTerm_lagrangian_eq_theta, h_translate, h_vac, map_smul, h_term,
          smul_eq_mul]
    _ = _ := by rw [← mul_assoc, h_chi, ofReal_mul, ofReal_inv, mul_assoc]

/-- For the zero term along a Lagrangian `L` of `S` and the vacuum vector `vacElem` translated by
`g`, all summands of the Hecke operator at a split place `w` (weights `transferWeight`, points
`transferPoint`, indexed by the subspaces `U` of `𝔽_w ^ n`) have the same phase: the sum of their
norms is at most the norm of their sum. -/
lemma New.SiegelWeil.sum_norm_mul_norm_zeroTerm_le (p k : ℕ) (hw : w.IsSplit) (L : Lagrangian S)
    (g : G E s) :
    ∑ U : Submodule (ResField w) (n → ResField w), ‖transferWeight p k (Fintype.card m) U‖ *
        ‖L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T)))‖ ≤
      ‖∑ U : Submodule (ResField w) (n → ResField w), transferWeight p k (Fintype.card m) U *
        L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T)))‖ := by
  -- For every `U` the zero term, times a power of the phase `υ.atUniformizer w`, is `r U * v` with
  -- `r U ≥ 0`.
  obtain ⟨v, r, hr⟩ := exists_zeroTerm_transferPoint_eq (T := T) hw L g
  -- The weight of `U` is a constant `c`, times a real number `a U ≥ 0`, times the phase in `hr`.
  let c : ℂ := qPochhammer w.q k (-√w.q ^ (2 * p))
  let a (U : Submodule (ResField w) (n → ResField w)) : ℝ :=
    (w.q ^ k * √w.q ^ (2 * p) / √w.q ^ Fintype.card m) ^ Module.finrank (ResField w) U *
      Nat.card (ResField w) ^ (Module.finrank (ResField w) U).choose 2
  have weight (U : Submodule (ResField w) (n → ResField w)) :
      transferWeight p k (Fintype.card m) U =
        c * a U * (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U := by
    simp only [transferWeight, heckePolyCoeff, a, c, neg_neg, div_eq_mul_inv, mul_inv, inv_inv]
    push_cast
    ring
  -- So each summand is a nonnegative real multiple of `c * v`.
  have nonneg (U : Submodule (ResField w) (n → ResField w)) : 0 ≤ a U * r U :=
    mul_nonneg (by positivity) (hr U).1
  have summand (U : Submodule (ResField w) (n → ResField w)) :
      transferWeight p k (Fintype.card m) U *
        L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T))) =
      (a U * r U : ℝ) * (c * v) := by
    linear_combination (norm := (push_cast [weight]; ring)) c * a U * (hr U).2
  simp only [← norm_mul, summand, ← sum_mul, ← ofReal_sum]
  simp only [norm_mul, norm_real, Real.norm_of_nonneg (nonneg _), ← sum_mul]
  exact mul_le_mul_of_nonneg_right (le_norm_self _) (by positivity)

end SplitPlace

end CuspidalVanishing

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.ThetaIntegrals
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Terms of theta kernels at rational matrices and basic laws of theta integrals

This file studies the theta kernel `New.pairTheta S T α β f` of a pair of hermitian spaces (S, T)
and the theta integral `New.Exchange.thetaIntegral S T α β f`, which is its integral over `[U(T)]`.
When S is split along an isotropic subspace (`New.Space.Splitting`), the terms of the kernel at
rational matrices are invariant under (x, h) ↦ (γ x, γ h) for rational γ in U(T). Some results
concern data with real part a Fock vector `v`, finite part `y ↦ φ (π y)` at the places `A` (where
`π` reads the components at `A`), and the vacuum elsewhere. For such data the file describes how the
two unitary groups act.

## Main definitions and results

* `New.Space.Splitting.exists_tsum_thetaTerm_le`: the terms are absolutely summable, with moderate
  growth in h.
* `New.Space.Splitting.exists_tsum_thetaTerm_schrodingerOp_le`: under a support condition on Ψ the
  sum of their absolute values is bounded in h.
* `New.Space.Splitting.hasIntegrableTerms_integrated_schrodingerOp`: so this sum is integrable over
  the adelic quotient of U(T) (`New.Space.Splitting.HasIntegrableTerms`).
* `New.Exchange.ReadsAt.pairWeil_localDatum_of_mem_stdLevel`, `New.Exchange.thetaIntegral_pairWeil`:
  how the two unitary groups act.
* `New.Exchange.IsTargetBounded`: a growth bound on the kernel, under which the integral is linear
  in the datum (`New.Exchange.exists_linear_thetaIntegral`) and automorphic
  (`New.Exchange.IsTargetBounded.isAutFunction_thetaIntegral`).
* `New.Exchange.ReadsAt.isTargetBounded`: the bound holds when `F ≠ 0`, `v` has all moments finite
  and `φ` is locally constant of compact support and vanishes off the right invertible matrices.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.pairWeil`: The action ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(x ↦ hxg⁻¹) on 𝒮(Hom(S, T)).
* `New.Space.integrated`, `New.Space.schrodingerOp`: The operators f ↦ v ⊗ f for a Fock vector v and
  f ↦ Ψ ⊗ f for a function Ψ on finite adelic vectors.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

/-!
## Terms of the theta kernel at rational matrices

Let S be split along an isotropic subspace (`New.Space.Splitting`, with frames k, l and complement
i). For a rational matrix x, `New.Space.Splitting.thetaTerm` is the term θ((ω(g, h) f)[x]) of the
theta kernel of the pair (S, T), where the slice f ↦ f[x] is `New.Space.Splitting.homSlice`.
-/

/-!
## The theta integral: group actions, linearity and automorphy

`New.Exchange.IsSchwartzVector v` says that all moments of the Fock vector `v` are finite.
`New.schwartzBruhat U` is the space of locally constant functions with compact support that vanish
outside `U`.
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space _root_.CompactlyCoherentSpace

variable {E : Type} {n n' : Type} {F : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {μ : NumberField.InfinitePlace E → ℤ} (S : Space E n s) (T : Space E n' s')
  -- `v` is the real part of a datum: a vector of the Fock model of `Hom(S, T)` at the real places
  {v : Fock.fockSpace (realSigns E (homSigns s s'))} [SemilocalField F]
  {A : Set (FinPlace E)} {φ : Matrix n' n F → ℂ} {π : 𝔸f E →+* F} {U : Set (Matrix n' n F)}
  (𝔠 : SplitTameChar E μ)

/-! ### A growth bound, and linearity of the theta integral -/

variable {S T} {α β : AutChar E} {f : 𝒮 (S.hom T)} {g : Gf E n} {h : Gf E n'}

/-! ### The action of the two unitary groups -/

/-- Acting on the datum by a pair `p` translates the theta integral on the right by `p.1`; the
component `p.2` in the group integrated over has no effect. -/
lemma thetaIntegral_pairWeil (p : G E s × G E s') (g : G E s) :
    thetaIntegral S T α β (pairWeil S T α β p f) g = thetaIntegral S T α β f (g * p.1) := by
  -- `thetaIntegral` is the lift of the constant function `1` for the kernel with its two groups
  -- swapped; `lift_equivariant` moves `p.1` to the argument, and translating `1` by `p.2` changes
  -- nothing.
  have h_lift :
      lift (pairThetaKer S T α β).swap f (fun _ : G E s' ↦ 1) (g * p.1) =
        lift (pairThetaKer S T α β).swap (pairWeil S T α β (p.1, p.2) f) (fun _ : G E s' ↦ 1) g :=
    (pairThetaKer S T α β).swap.lift_equivariant (isAutomorphic_const T 1) f p.2 p.1 g
  simpa [lift, thetaIntegral, pairTheta] using h_lift.symm

/-! ### Automorphy, and data that satisfy the growth bound -/

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Formula.WeilRange
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.SiegelWeil.Lagrangian end GRHReadable.New.SiegelWeil.Lagrangian
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Siegel sets and the Siegel–Weil formula in Weil's range

This file develops reduction theory for a hermitian space `S` split into `p` hyperbolic planes
(`P : New.SiegelWeil.CompleteSplitting S p`). It proves the Siegel–Weil formula for a space `T` of
rank greater than `2 p`. Write `a_x` for the Levi element `P.levi (Core.dyadicDiag x, 1)`, where
`New.Core.dyadicDiag x` is diagonal with entries `2 ^ x i` at the infinite places and `1` at the
finite places. Write `n(ν)` for `P.radicalElement 0 ν`. Siegel sets give the bound in the cusp used
in the proof of the formula.

## Main definitions and results

* `New.SiegelWeil.exists_compact_parabolic_normal_form`: a normal form `δ⁻¹ g = n(ν) a_x⁻¹ κ`
  adapted to a given rational Lagrangian.
* `New.SiegelWeil.exists_siegel_set`: every adelic point is `γ a_x κ` with `γ` rational, `x ≥ 0`,
  `κ` in a compact set.
* `New.SiegelWeil.exists_summable_zeroTerm_bound`: in Weil's range the zero terms
  `New.SiegelWeil.Lagrangian.zeroTerm`, composed with the normalised torus action
  `New.SiegelWeil.normalisedTorus` (`splitWeil S T`, the Weil representation on `𝒮 (S.hom T)`, of
  `a_x` scaled by `2 ^ (-d * card m * ∑ i, x i)`, with `d` the number of infinite places), are
  bounded by one summable function of the Lagrangian.
* `New.SiegelWeil.siegel_weil`: the mean of theta over `[U(T)]` is the sum of the zero terms.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.SiegelWeil.CompleteSplitting`: The splittings S = lE^p ⊕ kE^p into two isotropic frames l and
  k, which pair to p hyperbolic planes; `P.k` is the isotropic frame k and `P.kAdelic` is x⁻¹k, the
  same frame in standard coordinates.
* `New.Space.Splitting.levi`: The homomorphism GL_p(𝔸) × G(V₀) → G(V) sending (m, g₀) to the element
  with k ↦ km, ι ↦ ιg₀, l ↦ l m*⁻¹.
* `New.Space.Splitting.radicalElement`: `P.radicalElement 0 b`, written `n(b)`, is the unipotent
  element with k ↦ k and l ↦ l − k(½ȷ⁻¹(b + b*)), where ȷ is the purely imaginary element of
  `WeilData E`.
* `New.SiegelWeil.Lagrangian.zeroTerm`: The zero term along a Lagrangian L, which is the value at 0
  (`New.SiegelWeil.mixedValue`) in the Schrödinger model of a chosen complete splitting with
  kE^p = L.

## Relation to the literature

Siegel–Weil formula in the convergent range. Here a split space of rank 2p is paired
with a hermitian space of rank above 2p, both unimodular at every finite place, over a CM field `E`
with `WeilData E` (so it contains the 5040th roots of unity and E/E⁺ is unramified at the finite
places), and the Eisenstein series is written as a sum over Lagrangians. Source: A. Weil, Sur la
formule de Siegel dans la théorie des groupes classiques, Acta Math. 113 (1965), n° 52 Thm 5; the
method of proof follows Andrianov (1979), Harris (1981), and P. Garrett, The Siegel-Weil formula in
the convergent range (notes, 2005).

Reduction theory, namely the existence of Siegel sets. The compactness criterion of Mahler that it
uses is from `Lib.Adelic.Reduction.FiniteVolume`.
-/

/-! ## Siegel sets and uniform summability of the zero terms -/

section SiegelSets

namespace New.SiegelWeil

open _root_.ENNReal _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.Core _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Int _root_.Finset.Int _root_.GRHReadable.New.G _root_.Subsingleton _root_.Set.Subsingleton _root_.GRHReadable.New.SiegelWeil.Lagrangian
variable {E n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s}
  (T : Space E m t) (P : CompleteSplitting S p)

attribute [local simp] _root_.GRHReadable.New.SiegelWeil.radicalElement_eq_conj_levi
/-- Let `γ k` be orthogonal to the Lagrangian `L` of `S`, where `k` is the isotropic frame of the
complete splitting `P` (`h_orth` tests this on the frame of the chosen splitting of `L`), and let
`δ` be a rational isometry with `γ k = δ k y` for an invertible `y`. Then `L` is the Lagrangian
spanned by the columns of `δ k`: that is the Lagrangian of `(isometrySplitting δ).comp P`, the
splitting `P` moved by `δ`. -/
lemma lagrangian_isometrySplitting_comp_eq (L : Lagrangian S) {γ δ : U S.J} {y : GL p E}
    (h_orth : L.chosenSplitting.kᴴ * S.J * (γ.val.val * P.k) = 0)
    (h_frame : γ.val.val * P.k = δ.val.val * (P.k * y.val)) :
    CompleteSplitting.lagrangian ((isometrySplitting δ).comp P) = L := by
  -- The columns of `δ k` are orthogonal to `L`, so they lie in `L`.
  refine eq_of_le ?_
  rintro _ ⟨v, rfl⟩
  have h_zero : L.chosenSplitting.kᴴ * S.J * (δ.val.val * P.k) = 0 := by
    -- Cancel the invertible `y` in `γ k = δ k y`.
    rw [← Matrix.mul_one (_ * (δ.val.val * P.k)), ← y.mul_inv, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ y.val, Matrix.mul_assoc δ.val.val, ← h_frame, h_orth, Matrix.zero_mul]
  have h_dot : L.chosenSplitting.kᴴ *ᵥ S.J *ᵥ
      ((isometrySplitting δ).comp P).k.mulVecLin v = 0 := by
    simpa [Splitting.comp, isometrySplitting, Matrix.mul_assoc]
      using congrArg (· *ᵥ (v ∘ Sum.inr)) h_zero
  refine (L.property _).2 ?_
  rw [← congrArg Subtype.val L.lagrangian_chosenSplitting]
  exact forall_colSpan_dot_eq_zero_iff.2 h_dot

open _root_.Pointwise in
/-- Let `P` be a complete splitting of `S` into `p` hyperbolic planes and let `T` have rank greater
than `2 p`. There is a summable function `c` on the Lagrangians `L` of `S` such that, for every
`x : p → ℕ`, the operator norm of `Lagrangian.zeroTerm T L` composed with `normalisedTorus T P x` is
at most `c L`. Here the zero term along `L` sends `f` to its value at `0` in the Schrödinger model
of a splitting whose frame `k` spans `L`, and `normalisedTorus T P x` is `splitWeil S T` of the Levi
element `diag (2 ^ x i)` (entries `1` at the finite places) scaled by
`2 ^ (-d * rank T * ∑ i, x i)`, with `d` the number of infinite places. At `x = 0` this is the
convergence of the Eisenstein series in the Siegel–Weil formula. -/
lemma exists_summable_zeroTerm_bound (hm : 2 * Fintype.card p < Fintype.card m) :
    ∃ c : Lagrangian S → ℝ,
      Summable c ∧
      ∀ (x : p → ℕ) (L : Lagrangian S),
        ‖Lagrangian.zeroTerm T L ∘L normalisedTorus T P x‖ ≤ c L := by
  -- Put each `L` in the normal form `exists_compact_parabolic_normal_form` at `g = 1`, with torus
  -- exponents `d + t L`, `t L ∈ ℕ^p`. Then the term of `L` is `O(2 ^ (-f ∑ t L i * card m))` with
  -- `f = Core.numInfPlaces E`, while only `O(2 ^ (2 f ∑ t i * card p))` Lagrangians have a given
  -- `t`; the geometric series converges as `2 * card p < card m`.
  obtain ⟨Ω, hΩ, normal⟩ := exists_compact_parabolic_normal_form P
  obtain ⟨N, hN, hN_cover⟩ := IsCovolOneLattice.exists_compact_cover (ratMatrices E p p)
  -- The columns of `γ L * k` are orthogonal to `L`.
  choose γ hγ using fun L : Lagrangian S ↦
    exists_isometry_orthogonal P ⟨_, gram_lk _⟩ L.chosenSplitting.gram_kk
  choose δ x y ν hκ hy using fun L ↦ normal 1 (γ L)
  -- `d j` is a threshold below which a scaled rational entry in column `j` must vanish.
  let column (j : p) : Set (𝔸 E) := ⋃ i : n,
    (fun q : Matrix p p (𝔸 E) × _ ↦ (S.x.val * q.2⁻¹.adeleMatrix * P.kAdelic) i j) '' Ω
  choose d hd using fun j : p ↦ exists_eq_zero_of_zpow_mul_mem (B := column j) <|
    isCompact_iUnion fun i ↦ hΩ.image_of_continuous _
  -- Column `j` of `δ L * k` is rational, not zero, and `2 ^ x L j` times a bounded vector.
  have d_le (L : Lagrangian S) (j : p) : d j ≤ x L j := by
    refine not_lt.1 fun hlt ↦ ?_
    obtain ⟨i, hi⟩ := exists_mul_k_apply_ne_zero P (δ L) j
    refine hi (hd j (x L j) hlt ⟨_, ⟨i, rfl⟩, _, hκ L, ?_⟩)
    simp [← (adeleMatrix _).mul_assoc, ← map_inv, adeleMatrix_ratEmbed, dyadicDiag,
      Matrix.mul_assoc, actsOnFrame_levi, actsOnFrame_radicalElement]
    simp [kAdelic, ← Matrix.mul_assoc, mul_comm, ↓ ← Matrix.map_mul]
  choose t ht using fun (L : Lagrangian S) (j : p) ↦ le.dest (d_le L j)
  obtain rfl : (fun L j ↦ d j + t L j : Lagrangian S → p → ℤ) = x := funext₂ ht
  let K : Set (G E s) :=
    P.radicalElement 0 '' N * (fun q ↦ (P.levi (dyadicDiag d, 1))⁻¹ * q.2) '' Ω
  have hK : IsCompact K := (hN.image_of_continuous _).mul (hΩ.image_of_continuous _)
  -- Three uniform bounds: on the operators attached to points of `K`, on rational points of
  -- `K⁻¹ * K`, and on rational hermitian matrices in a scaled compact set.
  obtain ⟨R, hR⟩ := exists_zeroTerm_normalisedTorus_le T P P P.kCoord (by simp) hK
  obtain ⟨F, hF⟩ : ∃ F : ℕ, (S.ratEmbed ⁻¹' (K⁻¹ * K)).encard = F :=
    (tendsto_cofinite_cocompact_iff.1 (tendsto_coe_cofinite_of_isDiscrete S.ratEmbed_injective
      ⟨S.discreteTopology_Gamma⟩) _ (hK.inv.mul hK)).exists_encard_eq_coe
  obtain ⟨C, hC, herm_le⟩ := encard_hermitian_le <|
    ((isCompact_closedBall_prod_integral (E := E)).matrix.prod (hN.prod hΩ)).image_of_continuous
    fun (a, u, v, _) ↦ a * (u + uᴴ) * aᴴ - (v + vᴴ)
  -- Restate `hy` with matrices over `E`.
  replace hy (L : Lagrangian S) :
      (γ L).val.val * P.k = (δ L).val.val * (P.k * (y L).val) := by
    simpa [kAdelic, -map_inv, adeleMatrix_ratEmbed, coe_units_inv,
      inv_mul_eq_iff_eq_mul_of_invertible,
      (map_injective (toAdele (E := E)).injective).eq_iff, Matrix.mul_assoc,
      ↓ ← Matrix.map_mul] using hy L
  -- The unipotent of a rational `b L` moves `P.levi (dyadicDiag (t L), 1) * (δ L)⁻¹` into `K`;
  -- `InK L ρ` says this with `ρ` for `δ L`.
  let diagT (L : Lagrangian S) : GL p (𝔸 E) := dyadicDiag fun i ↦ t L i
  choose b b_mem using fun L ↦ show ∃ a : Matrix p p E,
      a.map toAdele + (diagT L).val * ν L * (diagT L).valᴴ ∈ N by
    simpa [ratMatrices] using hN_cover ((diagT L).val * ν L * (diagT L).valᴴ)
  let InK (L : Lagrangian S) (ρ : U S.J) : Prop :=
    P.radicalElement 0 ((b L).map toAdele) * P.levi (diagT L, 1) * S.ratEmbed ρ⁻¹ ∈ K
  have h_inK (L : Lagrangian S) : InK L (δ L) :=
    ⟨_, ⟨_, b_mem L, rfl⟩, _, ⟨_, hκ L, rfl⟩, by simp [diagT, ← inl_apply, -coe_diagGL,
      ↓ ← radicalElement_zero_mul, dyadicDiag, mul_assoc, _root_.zpow_add, ↓ ← Pi.mul_def]⟩
  have lag_eq (L : Lagrangian S) :
      CompleteSplitting.lagrangian ((isometrySplitting (δ L)).comp P) = L :=
    lagrangian_isometrySplitting_comp_eq P L (hγ L) (hy L)
  -- Counting: on a fibre of `t`, `InK L` depends only on `b L + (b L)ᴴ`, so `L` is determined by
  -- that hermitian matrix and the rational point `epsilon (InK L) * (δ L)⁻¹` of `K⁻¹ * K`.
  have fibre_le (x : p → ℕ) : ((t ⁻¹' {x}).encard : ℝ≥0∞) ≤
      C * .ofReal ((2 ^ Core.numInfPlaces E) ^ ∑ i : p, ∑ j : p, (x i + x j : ℤ).toNat) * F := by
    refine (mul_le_mul_left (herm_le fun i ↦ x i) F).trans' ?_
    rw_mod_cast [← hF, ← encard_prod]
    refine encard_le_encard_of_injOn
      (f := fun L ↦ (b L + (b L)ᴴ, Classical.epsilon (InK L) * (δ L)⁻¹))
      (fun L hL ↦ ⟨⟨by simp [add_comm], ?_⟩, ?_⟩) fun L hL M hM ↦ ?_
    · refine ⟨(_, _, _), ⟨dyadicDiag_inv_mem x, b_mem L, hκ L⟩, ?_⟩
      ext <;> simp [diagT, hL.symm, ← map_inv, add_sub_add_comm, mul_add, twoAtInfinity, field,
        dyadicDiag, _root_.zpow_add]
    · exact ⟨_, inv_mem_inv.2 (Classical.epsilon_spec ⟨_, h_inK L⟩), _, h_inK L,
        by simp [mul_assoc]⟩
    · simp +contextual [InK, diagT, radicalElement, ← Matrix.map_add, hL.trans hM.symm,
        ← (lag_eq L).congr (lag_eq M)]
  let bound (L : Lagrangian S) : ℝ≥0∞ :=
    R / ((2 ^ Core.numInfPlaces E) ^ ∑ i : p, t L i) ^ card m
  have h_finite : ∑' L : Lagrangian S, bound L < ∞ :=
    tsum_div_two_pow_lt_top R (by simp) hm hC fibre_le
  refine ⟨fun L ↦ (bound L).toReal, summable_toReal h_finite.ne,
    fun x L ↦ (_ ∘L _).opNorm_le_bound toReal_nonneg fun f ↦ ?_⟩
  -- The term of `L` is the term of `P.lagrangian` after `(δ L)⁻¹`; the factors `radicalElement` and
  -- `levi` of the point of `K` multiply its norm by `1` and by
  -- `√|det (dyadicDiag (t L))| ^ card m` (`norm_zeroTerm_parabolic_mul`).
  have h_term (g : 𝒮 (S.hom T)) : L.zeroTerm T g =
      P.lagrangian.zeroTerm T (splitWeil S T (S.ratEmbed (δ L)⁻¹, 1) g) := by
    rw [← zeroTerm_lagrangian_isometrySplitting_comp, lag_eq L]
  have h_norm (g : 𝒮 (S.hom T)) : ‖P.lagrangian.zeroTerm T (splitWeil S T
      (P.radicalElement 0 ((b L).map toAdele) * P.levi (diagT L, 1) * S.ratEmbed (δ L)⁻¹, 1) g)‖ =
      √(ideleAbs (diagT L).det) ^ card m * ‖L.zeroTerm T g‖ := by
    rw [mul_assoc, norm_zeroTerm_parabolic_mul (a := 1) (by simp [actsOnFrame_radicalElement]),
      norm_zeroTerm_parabolic_mul (actsOnFrame_levi ..), h_term]
    simp
  have h_bound : √(ideleAbs (diagT L).det) ^ card m *
      ‖L.zeroTerm T (normalisedTorus T P x f)‖ ≤ R * ‖f‖ := by
    simpa [← h_norm] using hR _ (h_inK L) x x rfl f
  simpa [bound, diagT, field, mul_comm, ideleAbs_det_dyadicDiag_natCast,
    Real.sqrt_sq_eq_abs] using h_bound

end New.SiegelWeil

end SiegelSets

/-!
## The Siegel–Weil formula in Weil's range

`New.SiegelWeil.normalisedTorus T P x`, for `x : p → ℕ`, is the normalised action of the torus
element `diag (2 ^ x i)` (at the infinite places) of the Levi subgroup of `P`. Let `ℓ` be the
difference of the two sides of `New.SiegelWeil.siegel_weil`. Splitting off one isotropic line and
using induction on the rank of `S`, `ℓ ∘ normalisedTorus T P x` tends to `0` as any `x ι → ∞`.
Siegel sets turn this into a bound in the cusp, from which
`New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm` gives `ℓ = 0`.
-/

section SiegelWeilFormula

open _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Filter _root_.Fintype _root_.GRHReadable.New _root_.Core _root_.GRHReadable.New.Core _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.SiegelWeil.Lagrangian _root_.Metric _root_.Subsingleton _root_.Set.Subsingleton _root_.Filter.Subsingleton

variable {E n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {t : m → ℤˣ}
  {S : Space E n s} (T : Space E m t) (P : SiegelWeil.CompleteSplitting S p)

/-- Let `P` be a complete splitting of `S` into `p` planes, let the rank of `T` exceed `2 p`, and
let `D₁` split off the isotropic line spanned by the column `ι` of `P.k`, with complement `S₁`. As
`x ι → ∞`, uniformly for `f` in a compact set `C`, the integral over `[U(T)]` of the difference
between the theta function of the zero term of `normalisedTorus T P x f` along the line and that of
`normalisedTorus T P x f` tends to `0`. Here `splitWeil` is the Weil representation of the pair of
unitary groups, `D₁.homSource T` is the splitting that `D₁` gives of the space on which it acts, and
`T.quotMeasure` is the measure of `[U(T)]`. -/
lemma New.SiegelWeil.tendsto_integral_theta_zeroTerm_sub
    (hm : 2 * card p < card m) {n₁ : Type} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ}
    {S₁ : Space E n₁ s₁} {ι : p} (D₁ : S.Splitting S₁ Unit)
    (hk : D₁.k = replicateCol Unit fun i : n ↦ P.k i ι) {C : Set (𝒮 (S.hom T))} (hC : IsCompact C) :
    Tendsto
      (fun z : (p → ℕ) × C ↦
        ∫ h : G E t, θ (S₁.hom T)
            (splitWeil S₁ T (1, h) ((D₁.homSource T).zeroTerm (normalisedTorus T P z.1 z.2))) -
          θ (S.hom T) (splitWeil S T (1, h) (normalisedTorus T P z.1 z.2)) ∂T.quotMeasure)
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0) := by
  -- The zero term is a mean of Heisenberg translates. Moved through the torus element, the
  -- translations shrink by `2 ^ x ι` at infinity, and `theta_normalisedTorus_le` bounds the error
  -- by `B h` times the modulus of continuity of the translates on `C`.
  -- `B h` bounds the normalised theta function at `h`, uniformly in the torus element.
  obtain ⟨B, hB_meas, hB_fin, h_theta⟩ :
      ∃ B : G E t → ENNReal,
        Measurable B ∧
        ∫⁻ (h : G E t), B h ∂T.quotMeasure ≠ ⊤ ∧
        ∀ (h : G E t) (x : p → ℕ) (f : 𝒮 (S.hom T)),
          ‖(S.hom T).θ (splitWeil S T (1, h) (normalisedTorus T P x f))‖ₑ ≤ B h * ‖f‖ₑ :=
    theta_normalisedTorus_le T P hm
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ f ∈ C, ‖f‖ ≤ R := hC.isBounded.exists_norm_le
  obtain ⟨Ω, hΩ, h_cover⟩ := IsCovolOneLattice.exists_compact_cover (ratVectors E (m × Unit))
  let translate (h : G E t) (y : m × Unit → 𝔸 E) (f : 𝒮 (S.hom T)) : 𝒮 (S.hom T) :=
    ϱ _ ((h⁻¹.adeleMatrix * T.dualFrame⁻¹.val).kronecker D₁.lCoordᵀ *ᵥ y) f
  -- `modulus (a, h)` is the largest distance of `translate h (a • y) f` from `f` for
  -- `y ∈ Ω` and `f ∈ C`.
  let modulus : C(𝔸 E × G E t, ENNReal) :=
    ⟨fun a ↦ sSup ((fun y ↦ ‖translate a.2 (a.1 • y.1) y.2 - y.2‖ₑ) '' Ω ×ˢ C),
      (hΩ.prod hC).continuous_sSup (by fun_prop [kronecker, kroneckerMap])⟩
  have modulus_le (a : 𝔸 E × G E t) : modulus a ≤ ENNReal.ofReal (R + R) :=
    sSup_le <| forall_mem_image.mpr fun ⟨_, f⟩ ⟨_, hf⟩ ↦ by
      grw [← ofReal_norm, norm_sub_le, (heisenbergRep _).norm_map, hR _ hf]
  have modulus_zero (h : G E t) : modulus (0, h) = 0 := by simp [modulus, translate, sSup_image]
  -- By dominated convergence the integral of `B * modulus` tends to `0` with the scalar `a`.
  have h_lim : Tendsto (fun a : 𝔸f E × (NumberField.InfinitePlace E → ℂ) ↦
      ∫⁻ h : G E t, B h * modulus (a.swap, h) ∂T.quotMeasure) (nhds 0) (nhds 0) := by
    let Φ (a : 𝔸f E × (NumberField.InfinitePlace E → ℂ)) (h : G E t) : ENNReal :=
      B h * modulus (a.swap, h)
    have h_integrable : ∫⁻ h : G E t, B h * .ofReal (R + R) ∂T.quotMeasure ≠ ⊤ :=
      (lintegral_mul_const _ hB_meas).trans_ne (by finiteness)
    have h_meas (a : 𝔸f E × (NumberField.InfinitePlace E → ℂ)) : Measurable (Φ a) := by fun_prop
    have h_bound (a : 𝔸f E × (NumberField.InfinitePlace E → ℂ)) (h : G E t) :
        Φ a h ≤ B h * .ofReal (R + R) := mul_right_mono (modulus_le _)
    have h_pointwise : ∀ᵐ h ∂T.quotMeasure, Tendsto (Φ · h) (nhds 0) (nhds (Φ 0 h)) :=
      (ae_lt_top hB_meas hB_fin).mono fun _ _ ↦
        Continuous.tendsto (by fun_prop (disch := order)) 0
    simpa [Φ, modulus_zero] using tendsto_lintegral_filter_of_dominated_convergence _
      (.of_forall h_meas) (.of_forall fun a ↦ .of_forall (h_bound a)) h_integrable h_pointwise
  refine tendsto_zero_iff_enorm_tendsto_zero.mpr (ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_)
  -- The scalar that is `M` at the finite places and `M / 2 ^ j` at infinity is small for a
  -- suitable integer `M` and large `j`.
  obtain ⟨M, hM, h_small⟩ : ∃ M : ℕ, M ≠ 0 ∧
      ∀ a ∈ Ô E, ∀ᶠ z : NumberField.InfinitePlace E → ℂ in nhds 0,
        ∫⁻ h : G E t, B h * modulus (Prod.swap (M * a, z), h) ∂T.quotMeasure ≤ ε :=
    mem_nhds_zero_finAdele_iff.mp (h_lim.eventually_le_const hε).curry_nhds
  let z (j : ℕ) : NumberField.InfinitePlace E → ℂ := (1 / 2 : ℝ) ^ j • ↑M
  have hz : Tendsto z atTop (nhds 0) := (summable_geometric_two.smul_const _).tendsto_atTop_zero
  filter_upwards [(hz.comp tendsto_comap).eventually (h_small 1 (one_mem _))] with ⟨x, f⟩ hx
  grw [enorm_integral_le_lintegral_enorm]
  refine le_trans (lintegral_mono fun h ↦ ?_) hx
  -- The torus element scales the row `D₁.lCoord`, and `h` commutes with the zero term.
  have h_torus := lCoord_mul_levi_dyadicDiag P D₁ hk x
  have h_comm (g : 𝒮 (S.hom T)) : splitWeil S₁ T (1, h) ((D₁.homSource T).zeroTerm g) =
      (D₁.homSource T).zeroTerm (splitWeil S T (1, h) g) := by
    simpa [splitWeil, D₁.card_eq, pow_succ, Prod.mk_one_one] using
      (D₁.homSlice_levi T _ 1 1 1 h 0 g).symm
  let F : 𝒮 (S.hom T) := splitWeil S T (1, h) (normalisedTorus T P x f)
  rw [h_comm, theta_apply, Splitting.zeroTerm_apply, ← edist_eq_enorm_sub]
  -- A mean lies in a closed ball if all values do.
  refine (convex_closedEBall ..).integral_mem isClosed_closedEBall (.of_forall fun q ↦ ?_)
    (isContPeriodic_along_k ..).integrable_out
  -- Write `q = M b` and move `b` into `Ω` by a rational `c`; the integrand is periodic.
  obtain ⟨b, hb⟩ : ∃ b : m × Unit → 𝔸 E, toAdele (M : E) • b = q.out :=
    ((Nat.cast_ne_zero (R := E).mpr hM).isUnit.map toAdele).smul_bijective.2 q.out
  obtain ⟨c, hc, hcb⟩ : ∃ γ ∈ ratVectors E (m × Unit), γ + b ∈ Ω := h_cover b
  let y : m × Unit → 𝔸 E := star (twoAtInfinity E ^ x ι)⁻¹.val • (M • c + q.out)
  have hy : (Prod.swap (M * 1, z (x ι)) : 𝔸 E) • (c + b) = y := by
    ext <;> simp [y, z, ← hb, twoAtInfinity, mul_add]
  let along (v : m × Unit → 𝔸 E) : _ :=
    F ((D₁.homSource T).iAdelic *ᵥ 0 + (D₁.homSource T).kAdelic *ᵥ v)
  have h_periodic : along (M • c + q.out) = along q.out :=
    (isContPeriodic_along_k F 0).2 _ (nsmul_mem hc M) q.out
  have h_mem : ‖translate h y f - f‖ₑ ≤ modulus (Prod.swap (M * 1, z (x ι)), h) :=
    le_sSup ⟨(c + b, f), ⟨hcb, f.prop⟩, by simp only [hy]⟩
  calc edist (along q.out) (θ _ F)
    _ = edist (along (M • c + q.out)) (θ _ F) := by rw [h_periodic]
    _ = ‖θ _ (splitWeil S T (1, h) (normalisedTorus T P x (translate h y f - f)))‖ₑ := by
      -- Commute the translation past `h` and the torus element, using `h_torus`.
      simp only [along, F, translate, y]
      simp [normalisedTorus, rho_pairWeil, -theta_apply, h_torus, ← mul_sub, ← theta_rho,
        splitWeil, ↓mulVec_smul, kronecker_mulVec_eq_matrixToVec, homSource_kAdelic,
        edist_eq_enorm_sub, Matrix.mul_assoc]
    _ ≤ B h * ‖translate h y f - f‖ₑ := h_theta h x _
    _ ≤ B h * modulus (Prod.swap (M * 1, z (x ι)), h) := mul_right_mono h_mem

/-- Let `T` have nonzero rank, and let the Lagrangian `L` of `S` not contain the column `ι` of
`P.k`, where `P` is a complete splitting `S = l E ^ p ⊕ k E ^ p` with isotropic frame `P.k`. Then
the zero term along `L` of `normalisedTorus T P x f` tends to `0` as `x ι → ∞`, uniformly for `f` in
a set `C` of norm at most `R`. Here `normalisedTorus T P x` is the normalised action of the torus
element `diag (2 ^ x i)`, and the zero term along `L` sends `f` to the mean of `θ (ϱ z f)` over the
maps `z : S → T` vanishing on `L`, adelic modulo rational. -/
lemma New.SiegelWeil.tendsto_zeroTerm_of_notMem (hm : card m ≠ 0) {L : Lagrangian S} {ι : p}
    (hL_notMem : P.k.col ι ∉ L.val) {C : Set (𝒮 (S.hom T))} {R : ℝ}
    (h_norm_le : ∀ f ∈ C, ‖f‖ ≤ R) :
    Tendsto (fun z : (p → ℕ) × C ↦ Lagrangian.zeroTerm T L (normalisedTorus T P z.1 z.2))
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0) := by
  -- Write `L = k' E^r` and extend `l'* J` from `L` to a rational `Y` that kills column `ι` of `k`.
  obtain ⟨⟨r, P'⟩, rfl⟩ : { P : (r : ℕ) × CompleteSplitting S (Fin r) // P.snd.lagrangian = L } :=
    L.completeSplitting
  obtain ⟨Y, hY, hYι⟩ : ∃ Y : Matrix (Fin r) n E,
      (∀ v ∈ P'.lagrangian.val, Y *ᵥ v = (P'.lᴴ * S.J) *ᵥ v) ∧ Y *ᵥ P.k.col ι = 0 := by
    obtain ⟨φ, hφ, hφι⟩ :=
      ((P'.lᴴ * S.J).toLin'.domRestrict P'.lagrangian.val).exists_extend_of_notMem hL_notMem 0
    exact ⟨LinearMap.toMatrix' φ, fun v hv ↦ by simpa using LinearMap.congr_fun hφ ⟨v, hv⟩,
      by simpa using hφι⟩
  have hYk : Y * P'.k = 1 :=
    ext_iff_mulVec.mpr fun v ↦ by simpa [← Matrix.mul_assoc] using hY _ ⟨v, rfl⟩
  have h_left_inv : Y.map (toAdele : E → 𝔸 E) * (S.x : Matrix n n (𝔸 E)) * kAdelic P' = 1 := by
    simp [kAdelic, ← Matrix.mul_assoc, ← Matrix.map_mul, hYk]
  obtain ⟨c, hc⟩ := exists_zeroTerm_normalisedTorus_le T P P' (Y.map toAdele * S.x.val) h_left_inv
    (isCompact_singleton (x := 1))
  -- Column `ι` of `Y k` vanishes, so the exponent `x ι` may be replaced by `0`.
  have hYkι (i : Fin r) : (Y * P.k) i ι = 0 := congrFun hYι i
  have bound (x : p → ℕ) (f : 𝒮 (S.hom T)) :
      ‖Lagrangian.zeroTerm T P'.lagrangian (normalisedTorus T P x f)‖ ≤
        c * ‖f‖ / ((2 ^ Core.numInfPlaces E) ^ x ι) ^ card m := by
    let u : p → ℕ := indicator {ι}ᶜ x
    -- `Z` applies `Y`, a left inverse of the frame of `P'`, to the columns of the frame of `P`.
    let Z : Matrix (Fin r) p (𝔸 E) :=
      Y.map toAdele * S.x.val * G.adeleMatrix (1 : G E s) * kAdelic P
    have h_same : Z * (dyadicDiag (x ·) : GL p (𝔸 E)).val =
        Z * (dyadicDiag (u ·) : GL p (𝔸 E)).val := by
      simp [Z, u, indicator, kAdelic, dyadicDiag, ← ext_iff, ← Matrix.mul_assoc, ← Matrix.map_mul,
        apply_ite, hYkι]
    have h_exp : ∑ i : p, (u i : ℤ) - ∑ i : p, (x i : ℤ) = -(x ι : ℤ) := by
      simp [u, indicator, ← Finset.sum_sub_distrib, apply_ite, ite_sub]
    simpa [h_exp, div_eq_mul_inv, Prod.mk_one_one] using hc 1 rfl x u h_same f
  refine squeeze_zero_norm (fun z ↦ (bound z.1 z.2).trans (by grw [h_norm_le _ z.2.prop])) ?_
  have h_grow : Tendsto (fun z : (p → ℕ) × C ↦ (((2 : ℝ) ^ Core.numInfPlaces E) ^ z.1 ι) ^ card m)
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) atTop :=
    (tendsto_pow_atTop hm).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (mod_cast by simp)).comp tendsto_comap)
  exact h_grow.const_div_atTop _

/-- Let `ℓ` be a continuous linear functional on `𝒮 (S.hom T)` that is invariant under the rational
points of `S`. Suppose that `ℓ (normalisedTorus T P x f)` tends to `0` as any `x ι → ∞`, uniformly
for `f` in compact sets, and that the zero terms are absolutely summable over the Lagrangians of
`S`. Then for each `f`, `‖ℓ (ω(g) f)‖` exceeds `∑' L, ‖zeroTerm L (ω(g) vacElem)‖` by at most a
constant independent of `g`. Here `ω(g)` is `splitWeil S T (g, 1)`, `vacElem` is the vacuum vector
of `𝒮`, `normalisedTorus T P x` is the normalised action of the torus element `diag (2 ^ x i)`, and
the zero term along a Lagrangian `L` sends `f` to the mean of `θ (ϱ z f)` over the maps `z : S → T`
vanishing on `L`, adelic modulo rational. -/
lemma New.SiegelWeil.bddAbove_norm_sub_tsum_norm_zeroTerm {ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ}
    (h_inv : ∀ (γ : U S.J) (f : 𝒮 (S.hom T)), ℓ (splitWeil S T (S.ratEmbed γ, 1) f) = ℓ f)
    (h_lim : ∀ C : Set (𝒮 (S.hom T)), IsCompact C → ∀ ι : p,
      Tendsto (fun z : (p → ℕ) × C ↦ ℓ (normalisedTorus T P z.1 z.2))
        (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0))
    (h_summable : ∀ f : 𝒮 (S.hom T),
      Summable fun L : Lagrangian S ↦ ‖Lagrangian.zeroTerm T L f‖)
    (f : 𝒮 (S.hom T)) :
    BddAbove
      (range fun g : G E s ↦
        ‖ℓ (splitWeil S T (g, 1) f)‖ -
          ∑' L : Lagrangian S,
            ‖Lagrangian.zeroTerm T L (splitWeil S T (g, 1) (vacElem (S.hom T)))‖) := by
  -- Write `g = γ a_x κ` with `κ` in a compact set (`exists_siegel_set`). The uniform limit settles
  -- all but finitely many `x`; for the others `a_x κ` ranges over a compact set.
  obtain ⟨Ω, hΩ, h_siegel⟩ := exists_siegel_set P
  -- `K` holds the translates of `f` by `κ ∈ Ω`, divided by the size `vacSize κ > 0` of the zero
  -- term of the translated vacuum.
  let vacSize (κ : G E s) : ℝ := ‖P.lagrangian.zeroTerm T (splitWeil S T (κ, 1) (vacElem _))‖
  let K : Set (𝒮 (S.hom T)) := (fun κ ↦ (vacSize κ)⁻¹ • splitWeil S T (κ, 1) f) '' Ω
  have h_vacSize : Continuous fun κ : G E s ↦ (vacSize κ)⁻¹ :=
    .inv₀ (by fun_prop) fun κ ↦ (norm_zeroTerm_vacElem_pos T P κ).ne'
  have hK : IsCompact K := hΩ.image (by fun_prop)
  let bad : Set (p → ℕ) := {x | ∃ v ∈ K, 1 < ‖ℓ (normalisedTorus T P x v)‖}
  have h_fin : bad.Finite := by
    -- For each `ι` the norm is at most `1` for large `x ι`, so each coordinate of a bad `x` lies
    -- in a finite set.
    have h_ev (ι : p) : ∀ᶠ j : ℕ in cofinite,
        ∀ z : (p → ℕ) × K, z.1 ι = j → ‖ℓ (normalisedTorus T P z.1 z.2)‖ ≤ 1 :=
      Nat.cofinite_eq_atTop.le (eventually_comap.mp
        ((h_lim K hK ι).norm.eventually_le_const (by simp)))
    exact (Finite.pi' h_ev).subset
      fun x ⟨v, hv, h_gt⟩ ι h_le ↦ h_gt.not_ge (h_le (x, ⟨v, hv⟩) rfl)
  let a (x : p → ℕ) : G E s := P.levi (dyadicDiag (x ·), 1)
  obtain ⟨B, hB₀, hB⟩ :
      ∃ B > (0 : ℝ),
        ∀ z ∈ (fun g : G E s ↦ ℓ (splitWeil S T (g, 1) f)) '' Set.image2 (· * ·) (a '' bad) Ω,
        ‖z‖ ≤ B :=
    (((h_fin.image a).isCompact.mul hΩ).image (by fun_prop)).isBounded.exists_pos_norm_le
  refine ⟨B, forall_mem_range.mpr fun g ↦ sub_le_iff_le_add'.mpr ?_⟩
  obtain ⟨γ, x, κ, hκ, rfl⟩ := h_siegel g
  -- `ℓ` does not see `γ`, which moves the zero term along each `L` to that along `σ L`.
  obtain ⟨σ, hσ⟩ :
      ∃ σ : Lagrangian S ≃ { L : Lagrangian S // colSpan (isometrySplitting γ).k ≤ L },
        ∀ (L : Lagrangian S) (f : 𝒮 (S.hom T)),
        Lagrangian.zeroTerm T (σ L) f = Lagrangian.zeroTerm T L (Splitting.zeroTerm f) :=
    exists_lagrangian_equiv_containing T (isometrySplitting γ)
  rw [mul_assoc, ← Prod.mk_one_mul_mk_one, ← rep_apply_apply, h_inv]
  by_cases hx : x ∈ bad
  · exact le_add_of_nonneg_of_le (by positivity)
      (hB _ (mem_image_of_mem _ (mul_mem_mul (mem_image_of_mem a hx) hκ)))
  have h_small : ‖ℓ (normalisedTorus T P x ((vacSize κ)⁻¹ • splitWeil S T (κ, 1) f))‖ ≤ 1 :=
    not_lt.1 fun h_gt ↦ hx ⟨_, mem_image_of_mem _ hκ, h_gt⟩
  -- Keep only the term of `σ P.lagrangian`; the torus scales it by the factor that normalises
  -- `normalisedTorus`.
  let v : 𝒮 (S.hom T) := splitWeil S T ((S.ratEmbed γ, 1) * (a x * κ, 1)) (vacElem (S.hom T))
  have h_term :
      ‖ℓ (splitWeil S T (a x * κ, 1) f)‖ ≤ ‖Lagrangian.zeroTerm T (σ P.lagrangian).val v‖ := by
    simpa [v, a, vacSize, hσ, zeroTerm_isometrySplitting, normalisedTorus,
      norm_zeroTerm_parabolic_mul (actsOnFrame_levi ..), rep_apply_apply, field,
      div_le_iff₀ (norm_zeroTerm_vacElem_pos ..), mul_assoc, ideleAbs_det_dyadicDiag_natCast,
      Real.sqrt_sq_eq_abs] using h_small
  exact (h_term.trans ((h_summable v).le_tsum _ fun L _ ↦ norm_nonneg _)).trans
    (le_add_of_nonneg_right hB₀.le)

/-- Let `D₁` split off the isotropic line spanned by the column `ι` of `P.k`. The Lagrangians of the
complement `S₁` correspond to the Lagrangians of `S` through that line, and the zero term along the
image of `L` is the zero term along `L` taken after the zero term along the line. -/
lemma New.SiegelWeil.exists_lagrangian_equiv_col_mem
    {n₁ : Type} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {S₁ : Space E n₁ s₁} {ι : p}
    (D₁ : S.Splitting S₁ Unit) (hk : D₁.k = replicateCol Unit fun i : n ↦ P.k i ι) :
    ∃ σ : Lagrangian S₁ ≃ {L : Lagrangian S // P.k.col ι ∈ L.val},
      ∀ (L : Lagrangian S₁) (f : 𝒮 (S.hom T)),
        Lagrangian.zeroTerm T (σ L).val f =
          Lagrangian.zeroTerm T L ((D₁.homSource T).zeroTerm f) := by
  obtain ⟨τ, hτ⟩ := exists_lagrangian_equiv_containing T D₁
  refine ⟨τ.trans (.subtypeEquivRight fun L ↦ ?_), hτ⟩
  -- The span of a single column lies in `L` exactly when the column does.
  have h_col : D₁.k.col PUnit.unit = P.k.col ι := congrArg (·.col PUnit.unit) hk
  simp [range_mulVecLin, range_unique, h_col]

/-- The induction step of the Siegel–Weil formula. In Weil's range, let `D₁` split off the line
spanned by the column `ι` of `P.k`, let the zero terms of `S` be summable and theta integrable, and
let the formula hold for the complement `S₁`. Then the difference of the two sides of the formula
for `S` at `normalisedTorus T P x f` tends to `0` as `x ι → ∞`, uniformly for `f` in a compact
set. Here Weil's range means `2 * card p < card m`, `θ` is the theta functional on the test
functions and `splitWeil` is the Weil representation of the pair of unitary groups. -/
lemma New.SiegelWeil.tendsto_tsum_zeroTerm_sub_integral_theta (hm : 2 * card p < card m)
    (h_summable : ∀ f : 𝒮 (S.hom T), Summable fun L : Lagrangian S ↦ Lagrangian.zeroTerm T L f)
    (h_int : ∀ f : 𝒮 (S.hom T),
      Integrable (fun h : G E t ↦ θ (S.hom T) (splitWeil S T (1, h) f)) T.quotMeasure)
    {n₁ : Type} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {S₁ : Space E n₁ s₁} {ι : p}
    (D₁ : S.Splitting S₁ Unit) (hk : D₁.k = replicateCol Unit fun i : n ↦ P.k i ι)
    (h_formula : ∀ f : 𝒮 (S₁.hom T),
      Integrable (fun h : G E t ↦ θ (S₁.hom T) (splitWeil S₁ T (1, h) f)) T.quotMeasure ∧
      ∫ h : G E t, θ (S₁.hom T) (splitWeil S₁ T (1, h) f) ∂T.quotMeasure =
        T.quotMeasure.real univ * ∑' L : Lagrangian S₁, Lagrangian.zeroTerm T L f)
    {C : Set (𝒮 (S.hom T))} (hC : IsCompact C) :
    Tendsto
      (fun z : (p → ℕ) × C ↦
        T.quotMeasure.real univ *
            ∑' L : Lagrangian S, Lagrangian.zeroTerm T L (normalisedTorus T P z.1 z.2) -
          ∫ h : G E t, θ (S.hom T) (splitWeil S T (1, h) (normalisedTorus T P z.1 z.2))
            ∂T.quotMeasure)
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0) := by
  -- The terms through the line give theta of `S₁` by the formula; those off the line tend to `0`.
  obtain ⟨σ, hσ⟩ := exists_lagrangian_equiv_col_mem T P D₁ hk
  let A : Set (Lagrangian S) := {L | P.k.col ι ∈ L.val}
  have h_on (g : 𝒮 (S.hom T)) :
      (T.quotMeasure.real univ : ℂ) * ∑' L : A, Lagrangian.zeroTerm T L.val g =
        ∫ h : G E t, θ (S₁.hom T) (splitWeil S₁ T (1, h) ((D₁.homSource T).zeroTerm g))
          ∂T.quotMeasure := by
    rw [(h_formula _).2]
    exact congrArg _ ((σ.tsum_eq _).symm.trans (tsum_congr (hσ · g)))
  have h_split (g : 𝒮 (S.hom T)) :
      T.quotMeasure.real univ * ∑' L : Lagrangian S, Lagrangian.zeroTerm T L g -
          ∫ h : G E t, θ (S.hom T) (splitWeil S T (1, h) g) ∂T.quotMeasure =
        ∫ h : G E t, (θ (S₁.hom T) (splitWeil S₁ T (1, h) ((D₁.homSource T).zeroTerm g)) -
            θ (S.hom T) (splitWeil S T (1, h) g)) ∂T.quotMeasure +
          T.quotMeasure.real univ * ∑' L : ↑Aᶜ, Lagrangian.zeroTerm T L.val g := by
    rw [integral_sub (h_formula _).1 (h_int g), ← h_on,
      ← (h_summable g).tsum_subtype_add_tsum_subtype_compl A]
    ring
  -- The terms off the line tend to `0` one by one, and are dominated by `b L * R`.
  obtain ⟨b, hb, h_term⟩ := exists_summable_zeroTerm_bound T P hm
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  have h_off : Tendsto
      (fun z : (p → ℕ) × C ↦
        ∑' L : ↑Aᶜ, Lagrangian.zeroTerm T L.val (normalisedTorus T P z.1 z.2))
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds (∑' _ : ↑Aᶜ, 0)) :=
    tendsto_tsum_of_dominated_convergence ((hb.mul_right R).subtype _)
      (fun L ↦ tendsto_zeroTerm_of_notMem T P hm.ne_bot L.prop hR) (.of_forall fun z L ↦
        ((Lagrangian.zeroTerm T L.val).comp (normalisedTorus T P z.1)).le_of_opNorm_le_of_le
          (h_term z.1 L) (hR _ z.2.prop))
  simpa [h_split, -theta_apply] using
    (tendsto_integral_theta_zeroTerm_sub T P hm D₁ hk hC).add
      (h_off.const_mul (T.quotMeasure.real univ : ℂ))

/-- If `T` has rank greater than `2 p`, the theta function `h ↦ θ (ω(1, h) f)` is integrable over
the quotient `[U(T)]` for every test function `f`, where `ω` is `splitWeil S T`. -/
lemma New.SiegelWeil.integrable_theta_splitWeil (P : SiegelWeil.CompleteSplitting S p)
    (hm : 2 * card p < card m) (f : 𝒮 (S.hom T)) :
    Integrable (fun h : G E t ↦ θ (S.hom T) (splitWeil S T (1, h) f)) T.quotMeasure := by
  -- It is dominated by `N h * ‖f‖ₑ`: this is `theta_normalisedTorus_le` at `x = 0`.
  obtain ⟨N, mN, hN, h_theta⟩ := theta_normalisedTorus_le T P hm
  refine ⟨by fun_prop, ?_⟩
  calc ∫⁻ h, ‖θ _ (splitWeil S T (1, h) f)‖ₑ ∂T.quotMeasure ≤ ∫⁻ h, N h * ‖f‖ₑ ∂T.quotMeasure :=
      lintegral_mono fun h ↦ by simpa [normalisedTorus_zero, -theta_apply] using h_theta h 0 f
    _ < ⊤ := (lintegral_mul_const _ mN).trans_lt (by finiteness)

end SiegelWeilFormula
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.OneVector.SiegelClassSum
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.SiegelWeil.CompleteSplitting end GRHReadable.New.SiegelWeil.CompleteSplitting
namespace GRHReadable.New.SiegelWeil.Lagrangian end GRHReadable.New.SiegelWeil.Lagrangian
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Siegel–Weil for one vector, Siegel's class sum formula and the ratio of masses

This file derives Siegel's formula for representation numbers from the Siegel–Weil formula
`New.SiegelWeil.siegel_weil`. It applies that formula to the hyperbolic plane and to the positive
definite space `stdSpace E κ` with form x*x, of rank at least 3. Laplace's integral for 1/Γ supplies
the archimedean factor.

## Main definitions and results

* `New.SiegelWeil.siegel_weil_one_vector`: the mean of `∑_ξ Ψ(h⁻¹ ξ)` is `Ψ(0)` plus the sum over
  β in E⁺ of the integrals `∫ Ψ(x) ψ(β x* x / 2) dx`.
* `New.SiegelWeil.siegel_weil_fourierCoeff`: the part of this formula that counts the vectors of
  one norm α ≠ 0, detected by a phase.
* `New.normDensity`: the density at α of a function Φ₀ of finite adelic vectors, a Fourier integral
  over the self-adjoint finite adeles.
* `New.classSum_eq_mul_normDensity`: for totally positive α, the class sum (`New.classSum`) of the
  numbers of representations of α by x*x, weighted by Φ₀, is the class sum of 1 times |D_E|^(1/4),
  the factors at the infinite places and the density of Φ₀ at α.
* One step of the mass formula, with an error term: `New.abs_log_mass_ratio_sub_le` estimates the
  ratio of the masses `New.mass E (j + 1)` and `New.mass E j` of the genera of standard lattices. It
  applies Siegel's formula `New.classSum_eq_mul_normDensity` to the vectors of norm `1` in the
  standard lattice, whose class sum is `New.mass E j` by `New.classSum_card_norm_one_eq_mass`, and
  bounds the density by a Gauss sum estimate.

Notions from other files:
* `New.SiegelWeil.mixedValue`: the slice f[x], the value of a test function f at a point x in the
  Schrödinger model. The function x ↦ f[x] is called the Schrödinger function of f.
* `New.SiegelWeil.Lagrangian.zeroTerm`: the functional ev_L attached to a Lagrangian L, the value
  at 0 in a Schrödinger model along L.
* `New.classSum`: the sum of a function over the classes of a level, weighted by 1/#Aut.
* `New.mass`: the mass of the genus of O_E^l, the sum of 1/#Aut over its classes.

## Relation to the literature

Known result: Siegel's formula for representing a number by a hermitian form. Here it is stated for
the representations of a totally positive number by a sum of at least three norms over a CM field
with enough roots of unity, a splitting character and a self-dual lattice, at any level and for any
nonnegative invariant test function. The singular series is left as one adelic Fourier integral, and
the formula is read off from the Siegel–Weil formula. The local densities are not evaluated: for the
standard lattice the integral is estimated by Gauss sums and a zeta value. Source: A. Weil, Acta
Math. 113 (1965), Thm 5 for one vector; classically, C. L. Siegel, Ann. of Math. 36 (1935), and
H. Braun, Zur Theorie der hermitischen Formen, Abh. Math. Sem. Hamburg 14 (1941).

Known result: Mass formula for unimodular hermitian lattices, as the ratio of consecutive masses.
Only this ratio in large rank is obtained, up to an explicit error that depends on the field only
through its degree, for CM fields with enough roots of unity (so unramified over the real subfield),
a splitting character and a self-dual rank-one lattice. It is derived from Siegel's formula for
vectors of norm one and a Gauss sum bound. Source: W. T. Gan, J. Hanke, J.-K. Yu, On an exact mass
formula of Shimura, Duke Math. J. 107 (2001); M. Kirschmer, Definite quadratic and hermitian forms
with small class number (2016), 4.2.7, 4.2.9.
-/

section OneVector

open _root_.NumberField _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.Int _root_.Finset.Int _root_.GRHReadable.AddChar _root_.AddChar _root_.GaussianFourier _root_.FractionalIdeal _root_.GRHReadable.New.SiegelWeil.CompleteSplitting _root_.GRHReadable.New.Space.Splitting _root_.Prod _root_.Fintype _root_.GRHReadable.New.SiegelWeil.Lagrangian _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.FourierTransform

/-! ### The Siegel–Weil formula for the hyperbolic plane -/

/-- Let `f` be a test function for the hyperbolic plane and `stdSpace E κ` with Schrödinger function
`Ψ`. Its zero term (the value at `0` in the Schrödinger model) along the isotropic line of
`l + j⁻¹ β k`, the frame of `shearSplitting β`, is `∫ Ψ(x) ψ(β x* x / 2) dx`, with `ψ` the standard
character `stdAddChar E`. -/
lemma New.SiegelWeil.zeroTerm_shearSplitting {E κ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype κ] [DecidableEq κ] {f : 𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ))}
    {Ψ : (κ → 𝔸 E) → ℂ}
    (hf : ∀ x : κ → 𝔸 E,
      mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) (replicateCol Unit x) f = Ψ x)
    (β : maximalRealSubfield E) :
    (lagrangian (shearSplitting β)).zeroTerm (stdSpace E κ) f =
      ∫ x : κ → 𝔸 E, Ψ x * stdAddChar E ((2⁻¹ : E) * ((β : E) * (star x ⬝ᵥ x))) := by
  -- It is the integral of the Schrödinger values for the opposite splitting, which differ from
  -- those for `D` by the character.
  set D : (hyperbolicSpace E Unit).Splitting (stdSpace E Empty) Unit := hyperbolicSplitting E Unit
  have h_kCoord :
      kCoord (shearSplitting β).symm = D.kCoord + star (toAdele (j⁻¹ * β.1)) • D.lCoord := by
    simp [kCoord, lCoord, lAdelic, kAdelic, shearSplitting, D, Splitting.symm, Matrix.add_mul,
      (hyperbolicSplitting E Unit).l.map_add, Matrix.map_smulₛₗ _ toAdele]
  -- The opposite splitting has the first frame `k` of `D`, so the two have the same zero term.
  have h_frame : ((shearSplitting β).symm.homSource (stdSpace E κ)).zeroTerm =
      D.homSlice (stdSpace E κ) 0 := by
    rw [homSlice_zero]
    exact (zeroTerm_homSource_congr _ _ D.gram_kk rfl).symm
  -- Write the zero term as an integral of source terms over `x : κ → 𝔸 E`.
  have h_integral : (lagrangian (shearSplitting β)).zeroTerm (stdSpace E κ) f =
      ∫ x : κ → 𝔸 E, θ ((stdSpace E Empty).hom (stdSpace E κ))
        ((shearSplitting β).symm.homSlice (stdSpace E κ) (replicateCol Unit x) f) := by
    have h_mixed : ((shearSplitting β).homSource (stdSpace E κ)).zeroTerm f =
        ∫ y : κ × Unit → 𝔸 E, ((shearSplitting β).symm.homSource (stdSpace E κ)).slice y f :=
      (shearSplitting β).symm.symm_homSource_zeroTerm_eq_integral (stdSpace E κ) f
    have h_source (x : Matrix κ Unit (𝔸 E)) : (shearSplitting β).symm.homSlice (stdSpace E κ) x =
        ((shearSplitting β).symm.homSource (stdSpace E κ)).slice (matrixToVec x) := by
      conv_lhs => rw [← x.one_mul]
      exact (shearSplitting β).symm.homSlice_eq_slice (stdSpace E κ) x
    rw [zeroTerm_lagrangian_eq_theta, h_mixed, ← (θ _).integral_comp_comm (by fun_prop),
      ← (volume_measurePreserving_piCongrLeft _ (.symm (.prodPUnit _))).integral_comp']
    simp only [h_source]
    rfl
  rw [h_integral]
  congr with x
  -- The source term is the character times the value at `0` of the source term for `D`.
  have h_value : D.homSlice (stdSpace E κ) (replicateCol Unit x) f 0 = Ψ x := hf x
  rw [homSlice, h_frame, ContinuousLinearMap.comp_apply, homSlice_rho, h_kCoord]
  simp [trace, Matrix.add_mul, Matrix.mul_assoc, h_value, ← map_mul, ← mul_assoc, mul_comm (Ψ x),
    div_eq_inv_mul, j_ne_zero]

/-! ### The vectors of one norm, detected by a phase -/

/-! ### The factors at the infinite places and the class sum -/

end OneVector

/-! ## Estimate for the ratio of consecutive masses -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.CompactLift.ThetaKernelDefs
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The jet matrix of a definite pair is a kernel for algebraic forms

An abstract theta kernel is an action of `G × G'` on a space of data, with a jet matrix for each
datum that is equivariant for the rational points. Such a kernel lifts algebraic forms from rank `n`
to rank `n'`.

* `New.IsLiftWeight`: the condition on ranks and weights under which the lift exists.
* `New.Kernel`: the abstract theta kernel.
* `New.Kernel.lift`, `New.Kernel.lift_equivariant`: the theta lift of a kernel and its equivariance
  under `G × G'`.
* `New.schurCoeffPoly`: the polynomial `Aᵀ S(z) ξ`, with `S = schur κ`.
  `New.dotProduct_schurJet_mulVec` writes the entries of the jet matrix as jets along it.
  `New.realPairWeil_schurCoeffPoly` gives the action of the real points on it, and
  `New.theta_pairWeil_schurCoeffPoly` its theta function as a coefficient of the jet matrix.
* `New.thetaKernel`: the kernel of the definite pair, which sends `f` to
  `schurJet κ (jetSeries _ c f)`.

Notions from other files:
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.finitePart`: The finite part 𝒮_f: the subspace of 𝒮(V) spanned by the translates of the
  vacuum under the finite Heisenberg operators `New.Space.finHeisenbergOp`.
* `New.rightStabilizer`: The subgroup of k in G with f(gk) = f(g) for all g.
* `New.AlgForm`: Smooth algebraic forms of weight (κ, e): functions φ on G_f with values in vectors
  indexed by `New.WeylIndex n κ`, with φ(γg) = ρ(γ)φ(g) for rational γ and an open stabiliser.
* `New.schurJet`: The matrix of jets of a power series along the entries of `schur κ`.

## Relation to the literature

Known; see `Lib.Weil.CompactLift.DefiniteThetaLift` for sources.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.G _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup

variable {E n n' : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {κ : InfinitePlace E → ℕ → ℕ}
  {eb e ea : InfinitePlace E → ℤ} {K : Subgroup (Gf E n)} {S : Type*} [AddCommGroup S] [Module ℂ S]
  (k : Kernel n n' κ e ea K S)

variable [IsLevel K]

variable [WeilData E]

/-- If the ranks fit `κ` (`New.FitsRanks`), the entries of `schur κ z` are homogeneous polynomials
in the entries of the variable matrices `z τ`. The degree is the number of boxes in the columns of
height below `card n'`. -/
lemma isHomogeneous_schur {Φ : Type} [Fintype Φ] [DecidableEq Φ] {κ : Φ → ℕ → ℕ}
    (h_fits : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    (schur κ (fun τ : Φ ↦ of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i :
      MvPolynomial (Φ × n' × n) ℂ).IsHomogeneous (boxes κ (card n')) :=
  isHomogeneous_iff_aeval_smul_X.2 fun c _ ↦ aeval_smul_X_schur h_fits c i' i

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.Equivariant
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The character `ψ_U` and the function `𝒲_φ`

Let `Y` be a grading of the hermitian space `V` (`New.Grading`): a splitting of its basis into a
set `X` and a string of `s` vectors. It gives the Bessel group `R = U ⋊ H`
(`New.Grading.besselGroup`). Here `U` (`New.Grading.unipotent`) is the group of points whose matrix
in rational coordinates, minus `1`, raises grades, and `H` is the unitary group of the standard
definite space on `X`, embedded by `New.Grading.inclX`. Write `U^{≥2}` for the points whose matrix
minus `1` raises grades by at least `2`.

This file defines the projection `R → H` (`New.Grading.leviPart`) and the function
`ψ_U (u) = ψ (½ ȷ tr (𝔢 u))` (`New.Grading.unipotentChar`). It shows that `ψ_U` is a character on
`U^{≥2}(𝔸)`, trivial on rational points and invariant under conjugation by `H(𝔸)`. It defines
`ψ_U`-equivariant functions on `[R]` (`New.Grading.IsEquivariant`) and the function `𝒲_φ`
(`New.Grading.sourceFn`) of an algebraic form `φ`. It shows that `𝒲_φ` is `ψ_U`-equivariant when `s`
is odd, since then `U = U^{≥2}`, and that it is the only such function with its values on `H`.

Notions from other files:
* `New.Grading.gradeOf`: the grade of a basis index, `0` on `X` and `s - 1 - 2 i` on the string
  vector `i`.
* `New.HasDegreeGe w' w d x`: the matrix `x` raises grades by at least `d`, that is `x b a = 0`
  whenever `w' b < w a + d`.
* `New.Grading.shift`: the rational endomorphism `𝔢` of `V` that sends each string vector to a
  multiple of the next one and kills `X` and the last string vector.
* `New.algFormCoeff 1 t φ`: the function `h ↦ t (conjWeylRep κ e h_∞⁻¹ (φ h_fin))` on `H(𝔸)` of an
  algebraic form `φ` and a linear functional `t` on its values.

## Relation to the literature

Known; see `Lib.Weil.Periods.Unfolding` for sources.
-/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix
noncomputable section
namespace New.Grading
variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-! ### The factor in `H` of an element of `R = U ⋊ H` -/

lemma mul_inv_inclX_leviPart_mem (r : Y.besselGroup) :
    r * (Y.inclX (Y.leviPart r))⁻¹ ∈ Y.unipotent := by
  obtain ⟨-, h_mem, -⟩ := Y.exists_besselGroup_proj.choose_spec
  exact h_mem r

/-- The kernel of the projection `R → H` is `U`. -/
lemma leviPart_eq_one_iff {r : Y.besselGroup} : Y.leviPart r = 1 ↔ (r : G E ε) ∈ Y.unipotent := by
  obtain ⟨-, -, -, h_ker, -⟩ := Y.exists_besselGroup_proj.choose_spec
  exact (h_ker r).symm

/-! ### The character `ψ_U` -/

/-! ### Equivariant functions and the function `𝒲_φ` -/

end New.Grading

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Seesaw
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts for families of characters over a real edge and the seesaw of periods

This file constructs theta lifts between two unitary groups for a whole family of characters at
once. For hermitian spaces `S`, `T` and characters `a`, `b` of the norm-one adeles,
`New.pairWeil S T a b` is the Weil representation of the pair. `New.modDatum` is a datum given by a
Fock vector at infinity and a function modulo `𝔪`, and a "type" is a kernel on the real points that
cuts out a space of forms.

## Main definitions and results

* `New.Exchange.modLift`, `New.Exchange.modTransposedLift`: the lift of forms from `S` to `T` and
  the transposed lift back.
* `New.Exchange.IsConjKernelPair`, `New.Exchange.IsEdgeFamily`: a pair of conjugate cuspidal types;
  a family of characters with common weights for which two such pairs and a polynomial form a real
  edge (`New.IsEdge`). `New.Exchange.isEdgeFamily_of_paramsCorrespond` produces edges from
  corresponding parameters.
* `New.Exchange.pairLift`, `New.Exchange.pairTransposedLift`, `New.Exchange.IsPairEdge`: lift,
  transposed lift and edge when the two characters of the pair are given separately. `IsPairEdge`
  has one type on each group and lets the two characters have different tame parts.
* `New.Exchange.IsEdgeFamily.exists_lift_eq_realConv`,
  `New.Exchange.IsEdgeFamily.petersson_lift_eq_mul_inner_modTransposedLift`: replacing the
  polynomial of the edge by another one changes the lift by right convolution with a continuous
  compactly supported function on the real points; the Petersson product of a form with this lift is
  a constant times that of its transposed lift. The function and the constant do not depend on the
  finite data.
* `New.Space.periodPairing`: the bilinear period `∫ M z * f z * y (j z * r)` of a form `f` on `S`
  and a form `y` on `T`, for a moderate weight with function `M` and map `j` and a real point `r`.
* `New.Exchange.seesaw_periods`: suppose the theta kernels of two pairs agree up to moderate weights
  on a spanning set of polynomials (`New.Exchange.IsSeesawMatched`). Then proportionality to a fixed
  vector passes from the periods of lifts (`New.Exchange.modLift`) to the periods of transposed
  lifts (`New.Exchange.modTransposedLift`).

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places (s the signs) and 1 at the finite places.
* `New.IsEdge`: a relation between kernels e, e' on the two real groups and a Fock vector Φ. The
  kernel e is a cusp kernel and the doubling zeta integral of Φ against ē is not zero. For a form of
  type e, the lift with Φ is a form of type e' if it has a level, and for a polynomial v the lift
  with v is the convolution of the lift with Φ by some α ∈ C_c. The same holds with the groups
  exchanged and the kernels ē', ē.
* `New.IsArrow`: the datum φ is an arrow e → e' for the theta kernel K if forms of type e on S are
  rapid and their lifts by φ are forms of type e' on T.
* `New.Space.Form`: `S.Form e` is the space of bounded automorphic functions on the group of `S`
  that right convolution with `e` fixes (when `e` is integrable).
* `New.modKernel`: the theta kernel of the datum `New.modDatum` made of the Fock vector of a
  polynomial and a function on matrices modulo `𝔪`. Along an edge the lift and the transposed lift
  integrate a form against this kernel, in the first and in the second variable.

## Relation to the literature

Known result: Seesaw identity for periods of theta lifts. Here the statement holds for two unitary
pairs whose kernels agree up to moderate factors for a spanning set of Fock polynomials. Both pairs
carry edge families (`IsEdgeFamily`), and the data are taken modulo an ideal. If finite sums of
periods of the lift are proportional to a fixed family of numbers at all real translates, then so
are those of the transposed lift. Source: S. Kudla, Seesaw dual reductive pairs, in Automorphic
forms of several variables (Katata 1983), Progr. Math. 46, Birkhäuser 1984, 244–268.

See also `Lib.Weil.Lift`.
-/

noncomputable section

namespace New.Exchange

open _root_.NumberField _root_.CompactlySupported _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  (l : InfinitePlace E → n → ℤ) (s : n → ℤˣ) {s' : n' → ℤˣ}

variable {l} {l' : InfinitePlace E → n' → ℤ} {s} (S : Space E n s) (T : Space E n' s')
  (a : ∀ (n : Type) [Fintype n], AutChar E)
  {𝔪 : Modulus E} (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)

/-- The theta lift of forms of type e on S to type e′ on T, for the characters `a n`, `a n'` and the
datum of the polynomial P and Ψ mod 𝔪. It is a chosen linear map (`formLift`) that equals the lift
integral whenever the lifts are forms of type e′. -/
abbrev modLift (e : GInf E s → ℂ) (e' : GInf E s' → ℂ) : S.Form e →ₗ[ℂ] T.Form e' :=
  formLift (pairThetaKer S T (a n) (a n')) e e'
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

/-- The transposed lift of forms of type e′ on T to forms of type e on S, for the same kernel and
datum as `New.Exchange.modLift`. No complex conjugation enters. -/
abbrev modTransposedLift (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) : T.Form e' →ₗ[ℂ] S.Form e :=
  formLift (pairThetaKer S T (a n) (a n')).swap e' e
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

/-! ### Pairs with two separately given characters -/

/-! ### Lifts along an edge family -/

end New.Exchange

/-! ## Periods of two forms and the seesaw between lift and transposed lift -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.Magnitudes
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Logarithmic bounds for the sizes of the data

The class `New.Data.HasLogBound D u F l` says `|F| ≤ exp l` for `u = true` (`New.Data.HasLogUpper`)
and `exp l ≤ F` for `u = false` (`New.Data.HasLogLower`). Instance search computes the exponent `l`
from the shape of `F`, and comparing exponents then proves inequalities between the numbers attached
to the data `D`. A table of the sizes is in `New.Reduction.Data.Sizes`.

## Main definitions and results

* `New.Data.HasLogBound.of_mem_Icc`: a quantity between two others inherits their exponents,
  weakened to a given one. `New.Data.HasLogBound.of_lower_of_upper` weakens the exponents of one
  quantity.
* `New.Data.lt_of_hasLogBound`, `New.Data.le_of_hasLogBound`, `New.Data.nat_lt_of_hasLogBound`,
  `New.Data.nat_le_of_hasLogBound`: an upper exponent of `F` below a lower exponent of `G` gives
  `F < G`, and so also `F ≤ G`. The comparison of exponents is a default argument, a linear problem
  in `log x`, `log x₁`, `log b`, `log log b`, `log log x₁` and `New.Parameters.constantBound` that
  `grind` decides from `New.Data.scale_inequalities`. So `D.le_of_hasLogBound` or
  `D.nat_le_of_hasLogBound` alone proves such an inequality.
* `New.Data.k_add_t_add_one_le_halfGap`: at the end, inequalities and parities of the ranks `m`,
  `k`, `r`, `t`, `n j` and of `halfGap`.

Notions from other files:
* `New.Data P`: the data for the parameters `P = (q₀, d)`, with `q₀` a modulus and `d` a prime,
  among them the scales `x`, `x₁`, `b` (`D.natX`, `D.natX₁`, `D.natB` as natural numbers) with their
  logarithms `logX`, `logX₁`, `logB`, the ranks `m`, `r`, the exponent `s = D.towerExp` with
  `2 ^ s = m ^ 22` and the primes `p₀`, `p₁` (`D.levelPrime`).
* `D.q₁ = q₀ * towerDeg s`: the order of the root of unity that generates the number field
  `E = P.E s` over `K = ℚ(√-d)`; `P.q₂ s = (q₀ d) ^ (s + 6)` is a multiple of `q₁ d`.
* `D.weight`: the weight at the places `D.Φ`; it is `b` on the set `D.bPlaces` of `b`-places and
  `offWeight = a / x₁` elsewhere, where `a = x b`.
-/

noncomputable section

open _root_.Real _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Finset.Nat _root_.NeZero

namespace New.Data

variable {P : Parameters} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-! ### Upper and lower bounds, and the rules for arithmetic operations -/

section

variable {D}

variable [HasLogBound D u F l]

variable [HasLogBound D u G l']

/-- Let `l` be an exponent of `F` of kind `u` (the instance `HasLogBound D u F l` among the
variables) and `c` an upper exponent of `|F| + 1`. Then `⌈F⌉₊` has the upper exponent `c` if `u` is
`true`, and the lower exponent `l` otherwise. -/
instance instHasLogBoundCastRealCeilIteEqBoolTrueOfHasLogUpperHAddAbsOfNat [D.HasLogUpper (|F| + 1) c] : HasLogBound D u ⌈F⌉₊ (if u then c else l) := by
  grind [HasLogBound, one_le_cast, ceil_lt_add_one, le_ceil, ceil_eq_zero]

end

/-! ### Comparing two quantities by their exponents -/

/-! ### Sizes of the derived parameters -/

/-! ### Inequalities and parities of the ranks -/

attribute [grind] t gap

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.Sizes
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sizes of the data

This file proves size estimates for admissible data `D : Data P`: for the scales, the ranks, the
field and the primes. The table recalls the main sizes, including those proved in the imported
files. Each quantity has bounds `exp l ≤ F` and `|F| ≤ exp l'` that instance search finds and
carries through sums, products and powers; `le_of_hasLogBound` proves `F ≤ G` by comparing the upper
exponent of `F` with the lower exponent of `G`, using the inequalities between the scales.

| quantity | size proved | degree in `x` |
|---|---|---|
| `s`, `l₀` | `s ≤ 32 log x`, `27 s < l₀ ≤ 81 s` | `0` |
| `log x₁`, `log b` | `(log x₁)⁶ ≤ log b`, `(log b)¹⁰⁰ ≤ x` | `≤ 1 / 100` |
| `m` | `[√x, 2 √x]` | `1 / 2` |
| `k`, `r`, `t` | `r` in `[x⁵, 3 x⁵]`, `k ≤ r ≤ 2 k`, `t = 5 r` | `5` |
| `n_m` | `k + m (t + 1)` | `11 / 2` |
| `2 ^ s`, `f`, `q₁` | `x¹¹ ≤ m ^ 22 = 2 ^ s ≤ f ≤ q₁ ≤ x¹²` | `11`; the upper bound is rounded up |
| `rootDisc`, `1 / Ω` | `[x¹⁰, x¹²]`, `[1, x¹³]` | `11`; the bounds are rounded |
| the gap `Δ = D.gap` | `2 r⁸` | `40` |
| `x₁` | `x ^ 10⁶ ≤ x₁` | at least `10⁶` |
| `b`, `a = x b`, the weights `κ` | `x₁ ^ 10⁶ ≤ b`, `a / x₁ ≤ κ ≤ b` | |
| `M = p₀ p₁` | `[b²⁰, b²²]` | |
| `N` | `log N` in `[m log b, 30 m log b]` | |

Notions from other files:
* `Data P`: admissible data over the parameters `P`; among its fields are the logarithms `logX`,
  `logX₁`, `logB` of the scales `x`, `x₁`, `b`, the numbers `m`, `r`, `towerExp` (the `s` of the
  table), the primes `levelPrime 0`, `levelPrime 1` and the level `N`.
* `D.E`: the CM field `K(ζ_{q₁})` over `K = ℚ(√-d)`, with `D.f` infinite places and root
  discriminant `rd_E = D.rootDisc`.
* `P.bigOmega s`: the real number `Ω = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E`.
-/

namespace New.Data

open _root_.Real _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Parameters

variable {P : Parameters} (D : Data P)

/-! ### Scales and the exponent of the tower -/

/-- The exponent `s = D.towerExp` of the tower of admissible data `D`, for which `2 ^ s = m ^ 22`
with `m = D.m ≥ 2`, is not zero. -/
lemma towerExp_ne_zero : D.towerExp ≠ 0 := by
  obtain ⟨e, -, hs⟩ : ∃ e : ℕ, D.m = 2 ^ (e + 1) ∧ D.towerExp = (e + 1) * 22 :=
    D.exists_m_eq_two_pow
  omega

/-! ### Ranks and invariants of the field

The numbers `m`, `k` are even and `r`, `t` are odd by the imported lemmas `m_even`, `k_even`,
`r_odd`, `t_odd`; hence every `n_j = k + j (t + 1)` is even (`New.Data.n_even`). -/

/-! ### Weights

The bounds `a / x₁ ≤ κ ≤ b` and `κ + x⁴² ≤ 2 b` for the weight `κ = D.weight σ` are the imported
lemmas `weight_mem_Icc`, `weight_le_b` and `weight_add_x_pow_le_two_mul_b`; those for the sequence
`D.shiftedWeight` are `shiftedWeight_mem_Icc` and `log_shiftedWeight_le`. -/

/-! ### Primes, levels and the number `Ω`

The bound `b²⁰ ≤ M ≤ b²²` is `M_mem_Icc`; the range for the level is `logLevelTarget_mem_Icc`,
`log_N_mem_Icc_logLevelTarget` and `log_N_mem_Icc`. How the three primes split in `E` is in
`New.Parameters.star_mem_iff_notMem`, `New.Parameters.intValuation_eq_of_mul_star` and
`New.Data.q_eq_levelPrime`. -/

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.LargeFunction
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel systems of discrete series type and a Bessel function large at a point

Given a unitary frame that diagonalises the form `New.Shape.J₁`,
`New.Filling.IsDiscreteSeriesBessel` ties an abstract Bessel system `New.BesselSystem` to a discrete
series parameter `l` and a weight `kw` of the subgroup `H = U(X₀)`. Let `𝖴` be the unipotent group
`New.Shape.Form.besselU` and let `R = 𝖴 H` be the Bessel group, realised as the subgroup
`New.Shape.besselGraph` of `G₁ × H`. There is a point `x` of bounded size at which the period of a
discrete series coefficient over `R` is large. For a parameter of large gap, the average of the
coefficient over `R` converges absolutely (`integrable_besselIntegrand`). It is a Bessel function
(`isBesselFunction_besselAverage`) that the kernel of the discrete series reproduces
(`convolve_besselAverage`).

## Main definitions and results

* `New.DiscreteSeries.UnitarySignFrame`: a unitary frame taking `J₁` to the diagonal matrix of signs
  `ε`.
* `New.Filling.IsDiscreteSeriesBessel`: the Bessel system has type `(l, kw)`.
* `New.DiscreteSeries.IsSteep.exists_stationary_point`: a point `x` of bounded length at which the
  period over `R` is large. It carries the stationary position of `U(X₀)` to the standard frame.

Notions from other files:
* `New.Shape.G₁`: the unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on X₀ = ℂ^κ, and one vector z with h(z, z) = −1. Its Gram matrix is
  `splitGram ϱ (middleGram κ 1)`, indexed by `New.Shape.BesselIndex`. Here n = ϱ + 1, k = |κ| and
  r is the dimension of the whole space.
* `New.Shape.besselGraph`: the Bessel group `R = 𝖴 H`, stored as the pairs of an element of G₁ and
  its image in H, with the measure `du dh`.
* `New.simpleRootSum`: the sum of the entries just above the diagonal on the frame e₁, …, e_ϱ, z.
* `New.besselLength`: for y in G₁, the infimum of ‖s y‖ + 1 over s in R; it is the length of y.
* `New.HCParam.HasLargeGap l A`: for `l = 2λ` with N coordinates, the entries are distinct, of the
  parity of N − 1, and entries of `λ` at coordinates of opposite sign are 500 N³ + A apart or more.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Periods` for related work. See
`Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure` for sources.
-/

noncomputable section

/-!
## The stationary point

The point `x` carries the stationary position of `H` in `G₁` to the standard frame, by Witt's
theorem.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.Matrix.Norms.L2Operator _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.RealPlace _root_.GRHReadable.New.Filling _root_.GRHReadable.New.IsHermitianInvolution _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup

namespace DiscreteSeries

variable {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}

variable [p : UnitarySignFrame 𝔰 ε]

/-- The first component `s ↦ x⁻¹ s x` of `besselPairHom x` is proper: `R` is closed in `G₁ × H` and
`H` is compact. -/
lemma isProperMap_besselPairHom_fst (x : 𝔰.G₁) :
    IsProperMap fun s : 𝔰.besselGraph ↦ (besselPairHom (ε := ε) x s).fst := by
  exact ((Homeomorph.smul (x⁻¹ : ConjAct 𝔰.G₁)).trans frameEquiv.toHomeomorph).isProperMap.comp
    (isProperMap_fst_of_compactSpace.restrict inferInstance)

variable {v : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ} {i₀ : Matrix 𝔰.BesselIndex 𝔰.κ ℂ}

/-- Split the coordinates of `G₁` into `X` and `2 n` more (by `e`), and those of `H` into `X` and
one more (by `τ`). Let the parameter `l` of `U(ε)` be steep with bound `B ≥ 1` (its lowest `K`-type
has weight `0` on `X` and decreasing weight in `[-3 B, -B]` on the others, where the signs
alternate), and let the lowest `K`-type of the parameter `u` of `H` have weight `a` at the last
coordinate and `0` on `X`. Let both parameters have entries of modulus at most `L` and large gap
(`HasLargeGap`: for `2λ` with `N` coordinates, entries of `λ` at coordinates of opposite sign differ
by at least `500 N³ + excess`), where `10 ^ 30 ((r + k)² log β)³ ≤ excess`. If `10 ^ 12 ≤ β`,
`r + k + L ≤ β`, `3 B + a ≤ b ^ 2` and `8 n r ≤ b`, there is a point `x` whose length
`besselLength x`, the infimum of `‖s x‖ + 1` over `s` in `R`, is at most `b ^ (5 n)`, and such that
the volume of `{‖x⁻¹ s x - 1‖ ≤ 1}` in `R` is at most `β ^ (20 (r + k)²)` times the modulus of the
period. The period is the integral over `s` in `R`, with image `t` in `H`, of `c_l(x⁻¹ s x)` times
the conjugate of `c_u(t)` times `exp (conj σ - σ)`. Here `c_l = l.dsCoeff` and `c_u = u.dsCoeff` are
the discrete series coefficients, and `σ = simpleRootSum s` is the sum of the entries of `s` just
above the diagonal on the frame `e₁, …, e_ϱ, z`. -/
theorem IsSteep.exists_stationary_point {X : Type} [Fintype X] {l : HCParam ε}
    {u : HCParam (1 : 𝔰.κ → ℤˣ)} {e : X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex} {B b β : ℝ}
    {a L excess : ℕ} (h_steep : IsSteep l B e) (τ : X ⊕ Unit ≃ 𝔰.κ)
    (ha : ∀ i : 𝔰.κ, u.lowestKType i = if i = τ (Sum.inr ()) then (a : ℤ) else 0)
    (hB : 1 ≤ B) (hb : 3 * B + a ≤ b ^ 2) (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b)
    (hl : l.HasLargeGap excess) (hu : u.HasLargeGap excess)
    (hL : ∀ i : 𝔰.BesselIndex, |l i| ≤ L) (hK : ∀ i : 𝔰.κ, |u i| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_rank : 𝔰.r + 𝔰.k + L ≤ β)
    (h_excess : 10 ^ 30 * ((𝔰.r + 𝔰.k) ^ 2 * β.log) ^ 3 ≤ excess) :
    ∃ x : 𝔰.G₁,
      besselLength x ≤ b ^ (5 * 𝔰.n) ∧
      𝔰.besselGraphMeasure.real
          {s : 𝔰.besselGraph | ‖(subOnePair (besselPairHom (ε := ε) x) s).fst‖ ≤ 1} ≤
        β ^ (20 * (𝔰.r + 𝔰.k) ^ 2) *
          ‖∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
            (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
            ∂𝔰.besselGraphMeasure‖ := by
  classical
  have : 𝔰.besselGraphMeasure.IsMulRightInvariant := 𝔰.besselGraphMeasure_isMulRightInvariant
  have : IsFiniteMeasureOnCompacts 𝔰.besselGraphMeasure :=
    𝔰.besselGraphMeasure_finiteOnCompacts
  have : Nonempty 𝔰.κ := ⟨τ (Sum.inr ())⟩
  -- The stationary position with `n` vectors, where the weight of `u` lies in `[0, a]`; there are
  -- `2 n` coordinates of `G₁` and one coordinate of `H` outside `X`.
  let e' : X ⊕ Fin 1 ≃ 𝔰.κ := ((Equiv.refl X).sumCongr finOneEquiv).trans τ
  have hX_sign (y : X) : (1 : 𝔰.κ → ℤˣ) (e' (Sum.inl y)) = 1 := Pi.one_apply _
  have hX_zero (y : X) : u.lowestKType (e' (Sum.inl y)) = 0 := by simp [e', ha]
  obtain ⟨v, i₀, hP, h_norm, -, -, h_pow_le⟩ :=
    h_steep.exists_isStationary (k := u) (e' := e') (d := 𝔰.ϱ) (B' := a) hB (by omega) hX_sign
      hX_zero (by simp) (Subsingleton.strictMono _) a.cast_nonneg (by simp [e', ha])
  -- The point: with `μ` the weight of the lowest `K`-type of `l` as a diagonal matrix, the vectors
  -- `μ ^ c v₁` continue `v₁, …, v_n`.
  have h_one_le : 1 ≤ 3 * B + a := by linarith [a.cast_nonneg (α := ℝ)]
  rw [pow_one] at h_norm
  obtain ⟨x, h_isometry, h_frame, h_len⟩ : ∃ x : 𝔰.G₁,
      (x.val * p.matrix).val * i₀ = 𝔰.definiteCols ∧ (x.val * p.matrix).val * v = 𝔰.frameCols ∧
        besselLength x ≤ 8 * 𝔰.n * (√𝔰.r * (3 * B + a) ^ (2 * 𝔰.ϱ + 2)) :=
    hP.exists_mul_eq_frameCols_and_besselLength_le h_norm (one_le_pow₀ h_one_le)
      hP.pow_mulVec_col_zero h_pow_le fun c c' hc ↦ by rw [hP.gram_pow_mulVec hc, h_norm]
  refine ⟨x, h_len.trans (mul_sqrt_mul_pow_le_pow hB hb hb_rank), ?_⟩
  -- The group of the position is `x⁻¹ R x`. The period over it bounds the volume of the set where
  -- both components have norm at most `β + 1`.
  let Large : Set 𝔰.besselGraph := {s : 𝔰.besselGraph |
    ‖((besselPairHom (ε := ε) x s).fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ β + 1 ∧
      ‖((besselPairHom (ε := ε) x s).snd : Matrix 𝔰.κ 𝔰.κ ℂ)‖ ≤ β + 1}
  have h_period : 𝔰.besselGraphMeasure Large ≤ ENNReal.ofReal (β ^ (20 * (𝔰.r + 𝔰.k) ^ 2) *
      ‖∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
        (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
        ∂𝔰.besselGraphMeasure‖) :=
    hP.period_lower_bound_of_surjective h_steep hB hX_sign hX_zero (by simp [ha, ite_nonneg])
      (by simp) hl hu hL hK hβ h_rank h_excess 𝔰.besselGraphMeasure
      (isProperMap_besselPairHom_fst x) (fun _ ↦ exists_besselPairHom_fst_eq h_frame)
      (lowersFlag_besselPairHom · h_frame) (inducesOn_besselPairHom · h_isometry h_frame)
  -- This set contains the unit ball, as `H` is compact.
  have h_ball : {s : 𝔰.besselGraph | ‖(subOnePair (besselPairHom (ε := ε) x) s).fst‖ ≤ 1} ⊆
      Large := by
    have hβ_one : 1 ≤ β := le_trans (by norm_num) hβ
    refine fun s hs ↦ ⟨(norm_le_insert' _ 1).trans (add_le_add (norm_one.trans_le hβ_one) hs), ?_⟩
    rw [besselPairHom_snd_val, CStarRing.norm_of_mem_unitary (U_one_mem_unitaryGroup s.val.snd)]
    linarith
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono h_ball).trans h_period)

end DiscreteSeries

end New

/-! ## The Bessel integral -/

namespace New.DiscreteSeries

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Complex _root_.Matrix.Norms.L2Operator _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.ENNReal _root_.GRHReadable.New.HCParam _root_.InnerProductSpace _root_.ContinuousLinearMap

variable {𝔰 : Shape} {I : Type*} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I] [DecidableEq I]
  [UnitarySignFrame 𝔰 ε]

/-- The map `(y, s) ↦ s y` carries the measures of 𝖴∖G₁ and of the Bessel group `R = 𝖴 H` to the
Haar measure of G₁. -/
lemma measurePreserving_unfold_besselGraphMeasure :
    MeasurePreserving (fun q : 𝔰.G₁ × 𝔰.besselGraph ↦ q.snd.val.fst * q.fst)
      (besselQuotMeasure.prod 𝔰.besselGraphMeasure) volume := by
  refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun (g : 𝔰.G₁ → ℝ≥0∞) (hg : Measurable g) ↦ ?_⟩
  simp (disch := fun_prop) only [lintegral_map, lintegral_prod,
    lintegral_unfold_besselGraphMeasure (x := 1) g hg, one_mul]

variable (l : HCParam ε) (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (x : 𝔰.G₁)
  (v : EuclideanSpace ℂ I)

/-- The ball whose volume is `besselBallVolume x` has finite measure, as the conjugation by `x` is
proper on `R`. -/
lemma besselBallVolume_ne_top : besselBallVolume (ε := ε) x ≠ ∞ :=
  measure_ball_ne_top_of_isProperMap 𝔰.besselGraphMeasure
    (j := (MonoidHom.fst _ _).comp (besselPairHom x)) (isProperMap_besselPairHom_fst x) 1

/-- The covering bound: let `N = 9 r ^ 2`. The integral of `(2 / ‖x⁻¹ s y‖) ^ N` over `s` in
`besselGraph` (the group `R`) is at most `16 ^ N` times `besselBallVolume x`, uniformly in `y`. The
norm is the operator norm in the frame of signs `ε` (via `frameEquiv`). -/
lemma lintegral_decay_le_besselBallVolume (y : 𝔰.G₁) :
    ∫⁻ s : 𝔰.besselGraph,
        .ofReal ((2 / ‖(frameEquiv (ε := ε) (x⁻¹ * (s.val.fst * y)) :
          Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖) ^ (9 * 𝔰.r ^ 2))
        ∂𝔰.besselGraphMeasure ≤
      .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x := by
  let j : 𝔰.besselGraph →* USign ε := (MonoidHom.fst _ _).comp (besselPairHom x)
  have hj_apply (s : 𝔰.besselGraph) : j s = frameEquiv (x⁻¹ * s.val.fst * x) := rfl
  -- The general covering bound for the proper map `j`, at the point `x⁻¹ y`.
  have hr : 0 < 𝔰.r ^ 2 := pow_pos Fintype.card_pos 2
  refine (lintegral_decay_le 𝔰.besselGraphMeasure (j := j) (isProperMap_besselPairHom_fst x)
    (by lia) (frameEquiv (x⁻¹ * y))).trans_eq' ?_
  simp_rw [hj_apply, ← map_mul, mul_assoc, mul_inv_cancel_left]

variable {l rep v} {excess : ℕ}

/-- For a unit vector `v` and a parameter `l` of gap `500 r³ + excess`, the integral over `R` of the
norm of `besselIntegrand l rep x v y` is at most `16 ^ (9 r ^ 2)` times `besselBallVolume x`, the
volume of `{‖x⁻¹ s x - 1‖ ≤ 1}` in `R`. -/
lemma lintegral_enorm_besselIntegrand_le (hv_norm : ‖v‖ = 1) (h_gap : l.HasLargeGap excess)
    (y : 𝔰.G₁) :
    ∫⁻ s : 𝔰.besselGraph, ‖besselIntegrand l rep x v y s‖ₑ ∂𝔰.besselGraphMeasure ≤
      .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x := by
  refine (lintegral_mono fun s ↦ ?_).trans (lintegral_decay_le_besselBallVolume x y)
  grw [enorm_besselIntegrand x hv_norm, ← ofReal_norm,
    norm_dsCoeffInFrame_le h_gap (Nat.zero_le excess), zero_add]

/-- For a continuous representation `rep`, a unit vector `v` and a parameter `l` of gap
`500 r³ + excess`, the integral over `R` defining `besselAverage l rep x v y` converges
absolutely. -/
lemma integrable_besselIntegrand (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) (y : 𝔰.G₁) :
    Integrable (besselIntegrand l rep x v y) 𝔰.besselGraphMeasure :=
  ⟨((continuous_besselIntegrand x h_cont).uncurry_left y).aestronglyMeasurable,
    (lintegral_enorm_besselIntegrand_le x hv_norm h_gap y).trans_lt
      (mul_lt_top ofReal_lt_top (besselBallVolume_ne_top x).lt_top)⟩

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a unit vector of `ℂ^I`,
`x` a point of `G₁`, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame` and large
gap. For `s = (g, h)` in `R` let `π(s)` be the scalar `wave (simpleRootSum g)` times the operator
`besselValueRep rep h` of `rep h`. Let `W = besselAverage l rep x v`, that is,
`W(y) = ∫_R c_λ(x⁻¹ t y) π(t)⁻¹ v dt` for the measure `du dh` on `R = 𝖴 H`. Then
`W(s y) = π(s) W(y)` for all `s` in `R` and `y` in `G₁`. -/
lemma besselAverage_mul (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) (s : 𝔰.besselGraph) (y : 𝔰.G₁) :
    besselAverage l rep x v (s.val.fst * y) =
      wave (simpleRootSum s.val.fst) •
        (besselValueRep rep s.val.snd).val (besselAverage l rep x v y) := by
  -- Substitute `t * s⁻¹` for `t`; the measure is right invariant and `simpleRootSum` is additive.
  have h_wave (t : 𝔰.besselGraph) : wave (-simpleRootSum (t.val.fst * s.val.fst⁻¹)) =
      wave (simpleRootSum s.val.fst) * wave (-simpleRootSum t.val.fst) := by
    simp [simpleRootSum_mul, Filling.simpleRootSum_inv, wave, ← exp_add, add_sub_add_comm]
  have h_point (t : 𝔰.besselGraph) : besselIntegrand l rep x v (s.val.fst * y) (t * s⁻¹) =
      wave (simpleRootSum s.val.fst) •
        (besselValueRep rep s.val.snd).val (besselIntegrand l rep x v y t) := by
    simp [besselIntegrand, h_wave, mul_assoc, smul_smul, mul_left_comm]
  rw [besselAverage, besselAverage, ← integral_mul_right_eq_self _ s⁻¹, funext h_point,
    integral_smul, integral_comp_comm _ (integrable_besselIntegrand x h_cont hv_norm h_gap y)]

/-- Let `rep` be a continuous unitary representation of `H`, `v` a unit vector, and `l = 2λ` a
parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Let `π` be the representation of
`R = 𝖴 H` that is `rep` on `H` and the character `ψ(u) = exp (σ - conj σ)`, `σ = simpleRootSum u`,
on the unipotent group `𝖴`. Then `W = besselAverage l rep x v`, given by
`W(y) = ∫_R c_λ(x⁻¹ s y) π(s)⁻¹ v ds`, is a Bessel function: it is bounded and measurable, with
`W(u y) = ψ(u) W(y)` for `u` in `𝖴` and `W(h y) = rep h W(y)` for `h` in `H`. -/
lemma isBesselFunction_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) : IsBesselFunction rep (besselAverage l rep x v) where
  stronglyMeasurable :=
    (continuous_besselIntegrand x h_cont).stronglyMeasurable.integral_prod_right
  bounded :=
    have h_le (y : 𝔰.G₁) : ‖besselAverage l rep x v y‖ₑ ≤
        .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x :=
      (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_enorm_besselIntegrand_le x hv_norm h_gap y)
    ⟨_, fun y ↦ toReal_mono (mul_ne_top ofReal_ne_top (besselBallVolume_ne_top x)) (h_le y)⟩
  map_unipotent_mul s hs y := by
    simpa using besselAverage_mul x h_cont hv_norm h_gap (𝔰.besselGraphChart ⟨⟨s, hs⟩, 1⟩) y
  map_unitary_mul k y := by
    simpa [simpleRootSum_eq_zero_of_mem_besselH, wave, besselValueRep] using
      besselAverage_mul x h_cont hv_norm h_gap (𝔰.besselGraphChart ⟨1, k⟩) y

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a unit vector of `ℂ^I`,
`x` a point of `G₁`, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame`, formal
degree `deg` and large gap. Let `W = besselAverage l rep x v`. Then convolution with the idempotent
kernel `e_λ = deg c_λ` reproduces `W`: `∫ e_λ(a⁻¹) W(y a) da = W(y)` for all `y` in `G₁`. -/
lemma convolve_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) :
    convolve (besselAverage l rep x v) (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) =
      besselAverage l rep x v := by
  -- Exchange the two integrals and use the product formula of the kernel `deg * c_λ`.
  have h_kernel : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  have h_reprod (g : 𝔰.G₁) :
      ∫ a : 𝔰.G₁, l.formalDegree * l.dsCoeffInFrame a⁻¹ * l.dsCoeffInFrame (g * a) =
        l.dsCoeffInFrame g := by
    have h_deg : (l.formalDegree : ℂ) ≠ 0 := ofReal_ne_zero.2 (formalDegree_pos h_gap).ne'
    have h_one : l.dsCoeffInFrame (1 : 𝔰.G₁) = 1 := by simp [dsCoeffInFrame]
    have h_product := h_kernel.integral_inv_mul_translate g 1
    simp only [mul_one, h_one, div_mul_cancel₀ _ h_deg] at h_product
    rw [← mul_right_inj' h_deg, ← h_product, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun a ↦ mul_left_comm ..)
  funext y
  have h_reprod_integrand (s : 𝔰.besselGraph) :
      ∫ a : 𝔰.G₁, (l.formalDegree * l.dsCoeffInFrame a⁻¹) • besselIntegrand l rep x v (y * a) s =
        besselIntegrand l rep x v y s := by
    simp [besselIntegrand, smul_smul _ (l.dsCoeffInFrame (_ : 𝔰.G₁)), ← mul_assoc,
      integral_smul_const, h_reprod]
  -- The double integral converges, by the covering bound and the integrability of the kernel.
  have h_int : Integrable (Function.uncurry fun (a : 𝔰.G₁) (s : 𝔰.besselGraph) ↦
      (l.formalDegree * l.dsCoeffInFrame a⁻¹) • besselIntegrand l rep x v (y * a) s)
      (volume.prod 𝔰.besselGraphMeasure) := by
    have h_integrand_cont : Continuous (besselIntegrand l rep x v).uncurry :=
      continuous_besselIntegrand x h_cont
    refine ⟨Continuous.aestronglyMeasurable (by fun_prop), (lintegral_prod_le _).trans_lt ?_⟩
    calc ∫⁻ a : 𝔰.G₁, ∫⁻ s : 𝔰.besselGraph,
          ‖(l.formalDegree * l.dsCoeffInFrame a⁻¹) • besselIntegrand l rep x v (y * a) s‖ₑ
          ∂𝔰.besselGraphMeasure
      _ ≤ ∫⁻ a : 𝔰.G₁, ‖l.formalDegree * l.dsCoeffInFrame a⁻¹‖ₑ *
          (.ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x) := by
        simp_rw [enorm_smul, lintegral_const_mul' _ _ enorm_ne_top]
        grw [lintegral_enorm_besselIntegrand_le x hv_norm h_gap]
      _ < ∞ := by
        rw [lintegral_mul_const'' _ (by fun_prop)]
        exact mul_lt_top h_kernel.integrable.comp_inv.hasFiniteIntegral
          (mul_lt_top ofReal_lt_top (besselBallVolume_ne_top x).lt_top)
  simp only [besselAverage, convolve, ← integral_smul, integral_integral_swap h_int,
    h_reprod_integrand]

/-- Let `rep` be a continuous unitary representation of `H`, `v` a unit vector, and `l = 2λ` a
parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Then
`W = besselAverage l rep x v`, given by `W(y) = ∫_R c_λ(x⁻¹ s y) π(s)⁻¹ v ds` with `π` the unitary
representation of `R = 𝖴 H` in `besselIntegrand`, is integrable for `besselQuotMeasure`, the measure
on G₁ that computes integrals over 𝖴∖G₁. -/
lemma integrable_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) : Integrable (besselAverage l rep x v) besselQuotMeasure := by
  -- The upper bound of `‖W‖` unfolds to the integral of `|c_λ|` over G₁.
  have h_coeff_int : Integrable (l.dsCoeffInFrame : 𝔰.G₁ → ℂ) :=
    (integrable_const_mul_iff (ofReal_ne_zero.2 (formalDegree_pos h_gap).ne').isUnit _).1
      (isIdempotentKernel_dsCoeffInFrame h_gap).integrable
  refine ⟨(isBesselFunction_besselAverage x h_cont hv_norm
    h_gap).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  calc _ ≤ ∫⁻ y : 𝔰.G₁, ∫⁻ s : 𝔰.besselGraph, ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ
          ∂𝔰.besselGraphMeasure ∂besselQuotMeasure :=
      lintegral_mono (enorm_besselAverage_le x hv_norm)
    _ = ∫⁻ g : 𝔰.G₁, ‖l.dsCoeffInFrame g‖ₑ :=
      (lintegral_unfold_besselGraphMeasure (‖l.dsCoeffInFrame ·‖ₑ) (by fun_prop)).symm
    _ < ∞ := h_coeff_int.hasFiniteIntegral

/-- The norm is a period. Let `rep` be a continuous unitary representation of `H`, `v` a unit
vector, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame`, formal degree `deg` and
large gap. Let `W = besselAverage l rep x v`. Then `deg ‖W‖₂ ^ 2 = ⟪v, W(x)⟫`, the norm being that
of L²(𝖴∖G₁), computed by `besselQuotMeasure`. -/
lemma formalDegree_mul_integral_norm_sq_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) :
    ((l.formalDegree * ∫ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ ^ 2 ∂besselQuotMeasure : ℝ) : ℂ) =
      ⟪v, besselAverage l rep x v x⟫_ℂ := by
  -- Insert the integral for one factor of `⟪W y, W y⟫`, unfold, and use that `e_λ` reproduces `W`
  -- at the point `x`.
  set W : 𝔰.G₁ → EuclideanSpace ℂ I := besselAverage l rep x v
  have hW : IsBesselFunction rep W := isBesselFunction_besselAverage x h_cont hv_norm h_gap
  have h_kernel : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  -- `Φ` is the integrand of `deg * ⟪W, W⟫` after one factor has been unfolded to G₁.
  let Φ (g : 𝔰.G₁) : ℂ := conj (l.formalDegree * l.dsCoeffInFrame (x⁻¹ * g)) * ⟪v, W g⟫_ℂ
  have hΦ_int : Integrable Φ := by
    obtain ⟨C, hC⟩ := hW.bounded
    refine (conjCLE.integrable_comp_iff.2 (h_kernel.integrable.comp_mul_left x⁻¹)).mul_bdd
      (c := ‖v‖ * C) hW.stronglyMeasurable.aestronglyMeasurable.const_inner (.of_forall fun g ↦ ?_)
    grw [norm_inner_le_norm, hC]
  have h_insert (y : 𝔰.G₁) : ∫ s : 𝔰.besselGraph, Φ (s.val.fst * y) ∂𝔰.besselGraphMeasure =
      l.formalDegree * (‖W y‖ ^ 2 : ℂ) := by
    have h_point (s : 𝔰.besselGraph) :
        Φ (s.val.fst * y) = l.formalDegree * conj ⟪W y, besselIntegrand l rep x v y s⟫_ℂ := by
      -- Move `π(s)` to the other side of the inner product, as `π(s)⁻¹ = π(s)*`.
      simp [Φ, W, besselAverage_mul x h_cont hv_norm h_gap, besselIntegrand, wave,
        ← Unitary.star_eq_inv, star, adjoint_inner_left, ← exp_conj, neg_add_eq_sub, mul_assoc]
    simp_rw [h_point, integral_const_mul, integral_conj,
      integral_inner (integrable_besselIntegrand x h_cont hv_norm h_gap y), inner_conj_symm]
    exact congrArg _ (inner_self_eq_norm_sq_to_K (W y))
  calc _ = ∫ y : 𝔰.G₁, ∫ s : 𝔰.besselGraph, Φ (s.val.fst * y)
          ∂𝔰.besselGraphMeasure ∂besselQuotMeasure := by
        simp_rw [h_insert, integral_const_mul, ← Complex.ofReal_pow, integral_complex_ofReal,
          Complex.ofReal_mul]
    _ = ∫ g : 𝔰.G₁, Φ g := by
      have h_unfold := measurePreserving_unfold_besselGraphMeasure (𝔰 := 𝔰)
      rw [← h_unfold.map_eq] at hΦ_int ⊢
      rw [integral_map h_unfold.aemeasurable hΦ_int.aestronglyMeasurable]
      exact (integral_prod _ (hΦ_int.comp_measurable h_unfold.measurable)).symm
    _ = ∫ a : 𝔰.G₁, ⟪v, (l.formalDegree * l.dsCoeffInFrame a⁻¹) • W (x * a)⟫_ℂ := by
      rw [← integral_mul_left_eq_self _ x]
      simp only [Φ, inv_mul_cancel_left, inner_smul_right, ← h_kernel.apply_inv]
    _ = ⟪v, convolve W (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) x⟫_ℂ :=
      integral_inner (hW.integrable_smul h_kernel.integrable.comp_inv x) v
    _ = ⟪v, W x⟫_ℂ := by rw [convolve_besselAverage x h_cont hv_norm h_gap]

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a vector of `ℂ^I` such
that `⟪v, rep k v⟫` is the coefficient of the parameter `u` at each `k` in `H`, and `l = 2λ` a
parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Let `π` be the representation of
`R = 𝖴 H` that is `rep` on `H` and the character `g ↦ exp (σ - conj σ)`, `σ = simpleRootSum g`, on
`𝖴`. Let `W = besselAverage l rep x v`. Suppose that `besselBallVolume x`, the volume of
`{‖x⁻¹ s x - 1‖ ≤ 1}` in `R`, is at most `P ≥ 0` times the modulus of the period
`∫_R c_λ(x⁻¹ s x) ⟪v, π(s)⁻¹ v⟫ ds`. Then it is at most `P` times the formal degree of `l` times
`‖W‖₂ ^ 2`, the norm being that of L²(𝖴∖G₁). -/
lemma besselBallVolume_le_of_period (h_cont : Continuous rep) (h_gap : l.HasLargeGap excess)
    {u : HCParam (1 : 𝔰.κ → ℤˣ)} {P : ℝ} (hP : 0 ≤ P)
    (hv : ∀ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), ⟪v, (besselValueRep rep k).val v⟫_ℂ = u.dsCoeff k)
    (h_period : 𝔰.besselGraphMeasure.real
        {s : 𝔰.besselGraph | ‖(subOnePair (besselPairHom (ε := ε) x) s).fst‖ ≤ 1} ≤
      P * ‖∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
        (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
        ∂𝔰.besselGraphMeasure‖) :
    besselBallVolume (ε := ε) x ≤ .ofReal P *
      (.ofReal l.formalDegree *
        ∫⁻ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  have h_sq : ‖v‖ ^ 2 = 1 := by simpa using congrArg norm (hv 1)
  have hv_norm : ‖v‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 h_sq
  have h_deg : 0 ≤ l.formalDegree := (formalDegree_pos h_gap).le
  -- The period is `⟪v, W x⟫`, as `conj c_u(h) = conj ⟪v, π(h) v⟫ = ⟪v, π(h)⁻¹ v⟫`.
  have h_inner : ∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
      (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
      ∂𝔰.besselGraphMeasure = ⟪v, besselAverage l rep x v x⟫_ℂ := by
    rw [besselAverage, ← integral_inner (integrable_besselIntegrand x h_cont hv_norm h_gap x)]
    simp [← hv, besselPairHom, laplaceIntegrand, besselIntegrand, wave, inner_smul_right,
      ← Unitary.star_eq_inv, star, adjoint_inner_right, neg_add_eq_sub, mul_assoc,
      mul_comm (cexp _), dsCoeffInFrame]
  have h_nonneg :
      0 ≤ l.formalDegree * ∫ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ ^ 2 ∂besselQuotMeasure :=
    mul_nonneg h_deg (integral_nonneg fun y ↦ sq_nonneg _)
  rw [h_inner, ← formalDegree_mul_integral_norm_sq_besselAverage x h_cont hv_norm h_gap,
    Complex.norm_of_nonneg h_nonneg] at h_period
  -- The set in `h_period` is the ball of `besselBallVolume`, by the definition of `subOnePair`.
  rwa [lintegral_enorm_sq (integrable_besselAverage x h_cont hv_norm h_gap)
      (isBesselFunction_besselAverage x h_cont hv_norm h_gap).memLp_top,
    ← ENNReal.ofReal_mul h_deg, ← ENNReal.ofReal_mul hP,
    le_ofReal_iff_toReal_le (besselBallVolume_ne_top x) (mul_nonneg hP h_nonneg)]

end New.DiscreteSeries

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Columns
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Levels of the chain, chain data, and the composite lift

The map `New.Data.compositeLift` on source forms is built from chains of `m` theta lifts
`X_0 → X_1 → ⋯ → X_m` between definite unitary groups, followed by restriction to the block `Y_m` of
one rank less. Here `X_j` is an index set of `𝗇_j = k + j(t + 1)` elements. The weight at stage `j`
is given by the column numbers `New.Data.columnCount` and the determinant exponents
`New.Data.lastEntry`. This file defines the levels and spaces of forms of the stages, the
restriction from `X_m` to `Y_m`, the kernels of the lifts, the glued datum at `N` in the
Schrödinger model, and chain data.

## Main definitions and results

* `New.Data.restrictedChain`: ∑_x Ψ(x) · (chain with the data of x), then `New.Data.restrictToY`.
* `New.Data.IsChainDatum`, `New.Data.compositeLift`: chain data, and the same map for the data glued
  above `N` in each double lift.

Notions from other files:
* `New.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `New.stdSpace`,
  inside the finite adelic group.
* `New.Data.n`: The rank 𝗇_j = k + j(t + 1) of X_j.
* `New.Data.columnCount`: The number of columns of height h < 𝗇_j at the infinite place τ in the
  weight on X_j; it does not depend on j. For h = 1 it is `D.a` at the places in `New.Data.aPlaces`
  and 0 elsewhere; for h = k ≠ 1 it is κ_1(τ) − ⌊𝗇_1 / 2⌋, with κ_j = `D.liftWeight j`; for h > k
  with h ≡ k mod t + 1 it is `D.gap` − (t + 1); otherwise it is 0.
* `New.chain` (in `New.UpperBound.Objects.LiftChains`): the composite of the first `j` theta lifts.
* `New.Data.chosenLevel` (in `New.UpperBound.Objects.LiftChains`): the integral elements that
  reduce to `1` at every chosen place, that is, at every prime divisor of `D.piM`.

## Relation to the literature

This file sets up the objects of the upper bound. Related work is listed with the results on them,
in `New.UpperBound.Divisibility.LocalDivisibility`, `New.UpperBound.Seesaw.SeesawIdentity` and
`New.UpperBound.Divisibility.ValuationAtLevel`.
-/

noncomputable section

/-!
## The glued datum at `N` in the Schrödinger model

For a set `P` with one place of each conjugate pair above `N`, functions of matrices at `P` define
operators on finite data (`IsSplitLevel.schrodingerOpAt`). For a double lift, the seesaw produces
the sum of translates `doubleLiftGluing`; read in the model at any such `P`, this sum is the glued
datum, with no constant.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.Fintype _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Space _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.SemilocalField
open scoped _root_.GRHReadable.TensorProduct _root_.TensorProduct

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  {m : Type} [Fintype m] [DecidableEq m]

/-- The projection `V.projOn S` on the vacuum at the places of `S` and their conjugates, restricted
to the finite part of the data space of `V`. -/
abbrev Space.vacuumProjFinPart {s : n → ℤˣ} (V : Space E n s) (S : Set (FinPlace E)) :
    Module.End ℂ V.finitePart :=
  (V.projOn S).toLinearMap.restrict fun _ ↦ projOn_mem_finitePart

end New

/-!
## Levels, spaces of forms and branching along the chain

* `New.Data.IsBranchingMap`: the properties of an integral branching matrix from `X_m` to `Y_m`.
  It intertwines the actions up to the character with exponents `New.Data.branchExponent`. Its
  operator norm is bounded, and over `ℂ` it spans the equivariant maps.

A weight is a pair `(κ, e)`: `κ τ h` counts the columns of height `h` of the diagram at `τ`, and
`e τ` is the power of the determinant (`New.weylRep`).
-/

end
end GRHReadable
end


