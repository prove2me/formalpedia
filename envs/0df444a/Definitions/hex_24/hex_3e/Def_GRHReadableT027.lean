-- Prove2me | Definitions.hex_24.hex_3e.Def_GRHReadableT027
-- name    : GRHReadableT027
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:29:27.988398+00:00
-- url     : https://prove2.me/theorems/243ec46c-1f87-5ea9-bef8-906071f55091
-- title:
--   Definitions bundle GRHReadableT027 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 236 declarations of that development: 37 definitions, 2 inductive types or structures, 7 instances and 190 theorems. The definitions and types are `GRHReadable.New.DescendsOnCoset`, `GRHReadable.New.FrobeniusCycle.IsEdgePairing`, `GRHReadable.New.FrobeniusCycle.allEdgesForms`, `GRHReadable.New.FrobeniusCycle.contractOtherCopies`, `GRHReadable.New.FrobeniusCycle.defectCone`, `GRHReadable.New.FrobeniusCycle.depthScaling`, `GRHReadable.New.FrobeniusCycle.edgeRestriction`, `GRHReadable.New.FrobeniusCycle.frobContraction`, `GRHReadable.New.FrobeniusCycle.multinomialExponent`, `GRHReadable.New.FrobeniusCycle.originFunctions`, `GRHReadable.New.FrobeniusCycle.partialAverage`, `GRHReadable.New.Hall.evalGL`, `GRHReadable.New.IsRootChoice`, `GRHReadable.New.ParahoricCosets`, `GRHReadable.New.Parameters.IsIdOrConjWithSign`, `GRHReadable.New.Parameters.betaKInE`, `GRHReadable.New.Parameters.deltaE`, `GRHReadable.New.Parameters.differentGenPhase`, `GRHReadable.New.Parameters.frobElem`, `GRHReadable.New.Parameters.galOfPlace`, `GRHReadable.New.Parameters.galOfPlaceInt`, `GRHReadable.New.Parameters.placeClass`, `GRHReadable.New.Parameters.placeMulEquiv`, `GRHReadable.New.Parameters.placeOfInt`, `GRHReadable.New.Parameters.relDifferentGen`, `GRHReadable.New.Parameters.sqrtNegDInE`, `GRHReadable.New.Parameters.toCycloField`, `GRHReadable.New.Parameters.zetaInt`, `GRHReadable.New.betaFactor`, `GRHReadable.New.expSubst`, `GRHReadable.New.linearSeries`, `GRHReadable.New.meanError`, `GRHReadable.New.powerPacking`, `GRHReadable.New.regularPart`, `GRHReadable.New.residueExponent`, `GRHReadable.New.seriesToCp`, `GRHReadable.New.shiftedTerm`, `GRHReadable.New.tensorDual`, `GRHReadable.New.tensorDualExcept`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.CM.KroneckerLimit`, `Lib.CM.Sigma.Basic`, `Lib.GLn.SchurModule.SchurMatrix`, `Lib.General.Algebra.IntegralPowerSeries`, `Lib.General.LinearAlgebra.HermiteForm`, `Lib.General.NumberTheory.SUnitsAndClassNumber`, `Lib.LocalGL.Green.HallAlgebra`, `Lib.LocalGL.Shintani.CosetRootChoice`, `Lib.PadicComparison.Descent.TestCategory`, `Lib.Shimura.ComplexTheta.DimensionFormula`, `Lib.Weil.Construction.WeilOperators`, `New.Derivatives.Field.PrimeDecomposition`, `New.Reduction.Data.FieldsAndPlaces`, `New.UpperBound.ElementaryDivisors.AveragingMap`, `New.UpperBound.ElementaryDivisors.DefectCount`, `New.UpperBound.ElementaryDivisors.Edges`.
--
--   **Imports.** It imports the bundles `GRHReadableT013`, `GRHReadableT014`, `GRHReadableT015`, `GRHReadableT016`, `GRHReadableT018` and `GRHReadableT019` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT035`, `GRHReadableT036`, `GRHReadableT042` and `GRHReadableT043`; the statements `GRHReadable.New.Hall.classInner_evalGL`, `GRHReadable.New.IsLabel.isIrreducibleChar_labelChar` and `GRHReadable.New.labelChar_degree_bounds`; the proof of `GRHReadable.New.Hall.classInner_evalGL`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fd.hex_3b.Def_GRHReadableT013
import Definitions.hex_2b.hex_b9.Def_GRHReadableT014
import Definitions.hex_31.hex_93.Def_GRHReadableT015
import Definitions.hex_60.hex_ea.Def_GRHReadableT016
import Definitions.hex_e6.hex_a9.Def_GRHReadableT018
import Definitions.hex_ed.hex_25.Def_GRHReadableT019

section
-- module Solutions.GRHReadable.Lib.Shimura.ComplexTheta.DimensionFormula
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta functions on complex tori: dimension formula, base points, multipliers

This file treats Appell–Humbert data `(B, χ)` with positive Riemann form `E` for a full lattice
`L` in a finite-dimensional complex space `V`. It proves the convergence of theta series and the
existence of a nonzero theta function. It proves that the square of the dimension of the space of
theta functions equals the index of `L` in its dual lattice, and that the twisted translations by
the dual lattice act irreducibly. It shows that multiples of a positive type have no base point.
It also defines the canonical multiplier and the normalised translations.

## Main definitions and results

* `New.IsAppellHumbert.finrank_sq_eq_relIndex`: for Appell–Humbert data with positive `E`,
  `(dim thetaSpace)² = [dual : L]`, the dimension is positive, and the twisted translations by the
  dual lattice span all endomorphisms of the space of theta functions; so the space is irreducible
  (`New.IsAppellHumbert.thetaSpace_le_of_thetaShift_mem`, `New.IsAppellHumbert.schur_lemma`).
* `New.IsAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero`: for Appell–Humbert data with
  positive `E` and `n ≥ 2` the theta functions of type `(n B, χ ^ n)` have no common zero.
* `New.ThetaTori.canonicalMultiplier`, `New.ThetaTori.normalizedShift`: a canonical multiplier
  `exp (πi E(b x, x))` for a linear map `b`, and the twisted translations divided by it, which, for
  Appell–Humbert data and `b` with `E (b u) w = E u w - E u (b w)`, obey a Heisenberg law
  (`New.IsAppellHumbert.normalizedShift_normalizedShift`).

Notions from other files:
* `New.RealComplexForm.thetaSpace`: the entire `f` with
  `f (z + l) = χ l * exp (B l z + B l l / 2) * f z` for `l ∈ L`.
* `New.RealComplexForm.thetaShift`: translation by `a` twisted by `exp (-(B a z + B a a / 2))`.
* `New.RealComplexForm.dualLattice`: the `v` in `V` with `E(v, l)` an integer for all `l` in `L`.

## Relation to the literature

Frobenius' dimension formula and irreducibility of the theta group. Here the statement is
basis-free, with the square of the dimension equal to the index of the lattice in its dual. It is
proved together with irreducibility from a theta kernel on the torus without a symplectic basis, and
the orthogonality relation and the absence of base points follow. Source: G. Frobenius, Über die
Grundlagen der Theorie der Jacobischen Functionen, Crelle 97 (1884); Birkenhake–Lange, Complex
Abelian Varieties, 3.2.7, 4.1.5, 6.4; survey of proofs in D. Bump, A. Pekker, Proc. AMS 130 (2002)
3473–3481.

See also `Lib.Shimura.Uniformisation.AppellHumbert`.
-/

noncomputable section

/-!
## Multiples of a positive type have no base point

Throughout, `L` is a full lattice in a finite-dimensional complex space `V`, and `(B, χ)` are
Appell–Humbert data for `L` (`New.IsAppellHumbert`) whose Riemann form is positive
(`New.IsPosRiemann`).
-/

/-!
## The canonical multiplier and normalised translations

* `New.ThetaTori.canonicalMultiplier`: for a linear map `b`, the multiplier `exp (π i E(b x, x))`,
  defined on all of `V`. By `New.ThetaTori.isAppellHumbert_canonicalMultiplier` it satisfies the
  Appell–Humbert conditions `New.IsAppellHumbert` if b + b* = 1 (adjoint for `E`), the real part of
  `B` is symmetric and `E(b L, L)` is integral.
* `New.ThetaTori.normalizedShift`: the twisted translation `New.RealComplexForm.thetaShift B x`
  divided by this multiplier. The theta functions are the entire functions fixed by it along `L`
  (`New.ThetaTori.mem_thetaSpace_iff_normalizedShift`). If b + b* = 1 and `B` admits some
  Appell–Humbert multiplier, it obeys the Heisenberg law
  `New.IsAppellHumbert.normalizedShift_normalizedShift`.
-/

namespace New

open _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.ThetaTori

variable {V V' ι : Type} [FinComplexSpace V] [FinComplexSpace V']
  (B : RealComplexForm V) (b : V →L[ℂ] V) {L : Submodule ℤ V}

variable {B : LatticeForm L} {b} {x y : V} {f : V → ℂ}

/-- The theta functions for L, B and the canonical multiplier of b are the entire functions
fixed by the normalised translations by the elements of L. -/
lemma ThetaTori.mem_thetaSpace_iff_normalizedShift :
    f ∈ B.thetaSpace (canonicalMultiplier B b) ↔
      Differentiable ℂ f ∧ ∀ l ∈ L, normalizedShift B b l f = f := by
  refine Iff.and Iff.rfl ?_
  -- Both sides say `f (z + l) = exp (π i E(b l, l)) * exp (B l z + B l l / 2) * f z`.
  simp [mul_right_comm, canonicalMultiplier, exp_add, normalizedShift, funext_iff,
    thetaShift_apply, exp_neg, fieldEq]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Sigma.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDiscreteTopologyDiscreteUnits _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sigma and Weierstrass functions, lattice invariants and lattices with complex multiplication

Let `L` be a period pair with lattice Λ, Weierstrass function ℘ and invariants g₂, g₃. The sigma
function `PeriodPair.σ` is built as an odd theta function for the form H(l, z) = (π/A)·l̄·z, where A
is the area of Λ; it differs from the classical sigma function by a factor exp(cz²). Its addition
formula and the description of the theta functions for twice the form give the duplication formula
of σ and the classical facts on ℘.

## Main definitions and results

* `New.IsAppellHumbert.theta_eq_zero_iff_mem_lattice`, `New.IsAppellHumbert.deriv_theta_ne_zero`,
  `New.IsAppellHumbert.thetaSpace_two_eq_span_pair`: a theta function f ≠ 0 for (H, χ) with
  f(0) = 0 has simple zeros exactly on Λ, and ℘f² and f² span the theta functions for (2H, χ²);
  `New.IsAppellHumbert.thetaSpace_two_eq_span` collects the three.
* `PeriodPair.σ`, `New.sigma_add_mul_sigma_sub`: for u and v outside Λ,
  σ(u + v)σ(u − v) = (℘(v) − ℘(u))σ(u)²σ(v)².
* `PeriodPair.exists_weierstrassP_eq_of_cubic`: every point of `y² = 4x³ - g₂x - g₃` is
  `(℘ z, ℘' z)`.
* `New.sigma_two_mul`: the duplication formula `σ(2z) = -℘'(z) σ(z)⁴`.
* `New.CMLattice d`: a lattice `Λ` with a point `t` of order two such that `℘''(t) = 2` and a
  square root `a₁` of `12 ℘(t)`. For `d ≠ 0` the lattice is also stable under multiplication by
  `New.quadInt d`, and neither `ω t` nor `ω̄ t` lies in it, where `ω = New.quadGen d`.
* `New.exists_lattice_eq_mul_tau`: every lattice is a(ℤτ + ℤ) with τ in the upper half plane.
* `New.g₂_eq_eisenstein`, `New.g₃_eq_eisenstein`, `New.g₂_pow_three_sub_g₃_sq_eq_discriminant`: g₂,
  g₃ and g₂³ − 27 g₃² of that lattice in terms of E₄(τ), E₆(τ) and Δ(τ).
* `New.exists_lattice_of_g₂_g₃`: conversely, every pair (a, b) with a³ − 27 b² ≠ 0 is (g₂, g₃) of a
  lattice (uniformization). The proof finds τ as a zero of a form of weight 12 that tends to 1 at
  the cusp: without a zero, its inverse would be a nonzero modular form of negative weight.

Notions from other files:
* `New.RealComplexForm.thetaSpace` Λ B χ: the entire f with f(z + l) = χ(l)·exp(B(l, z) + B(l,
  l)/2)·f(z) for l ∈ Λ. A `New.ThetaTori.LatticeForm Λ` is a form B that carries Λ in its type.
* `New.RealComplexForm.riemannForm`: the Riemann form of B, E(u, v) = Im(B(u, v) − B(v, u))/(2π).
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on Λ one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)).

## Relation to the literature

Known result: Sigma and theta functions of a lattice, their addition and doubling formulas, and
uniformisation. Here sigma is the odd section of a canonical factor of automorphy rather than a
product, and the origin is moved to a point of order two. Uniformisation comes from the vanishing of
modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
(1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.
-/

noncomputable section

/-!
## The sigma function of a lattice and its addition formula

The sigma function is not defined by the Weierstrass product.
-/

section SigmaFunction

open _root_.Complex _root_.ComplexConjugate _root_.Module _root_.Basis _root_.Module.Basis _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.Submodule _root_.GRHReadable.New _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.IsAppellHumbert

variable (L : PeriodPair) {m : ℕ} {χ f g : ℂ → ℂ}

namespace New

variable {L}

/-- If multiplication by the complex number a maps the lattice of L into the lattice of M, then
a·ā·area(L) = N·area(M) for some natural number N. -/
lemma exists_isIsogeny_of_mul_mem_lattice {M : PeriodPair} {a : ℂ}
    (ha : ∀ x ∈ L.lattice, a * x ∈ M.lattice) : ∃ N : ℕ, L.IsIsogeny M a N := by
  -- The Riemann form of `M` at `a ω₁, a ω₂` is an integer `n` with `|n| = |a|² area L / area M`.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, M.hermitianForm.riemannForm (a * L.ω₁) (a * L.ω₂) = n :=
    isAppellHumbert_hermitianForm.le_dualLattice (ha _ L.ω₁_mem_lattice) _ (ha _ L.ω₂_mem_lattice)
  have form_eq : (n : ℝ) = ‖a‖ ^ 2 * (conj L.ω₁ * L.ω₂).im / M.area := by
    rw [← hn, riemannForm_hermitianForm, map_mul, mul_mul_mul_comm, conj_mul', ← ofReal_pow,
      im_ofReal_mul]
  have area_eq : ‖a‖ ^ 2 * L.area = (n.natAbs : ℝ) * M.area :=
    calc ‖a‖ ^ 2 * L.area = |‖a‖ ^ 2 * (conj L.ω₁ * L.ω₂).im| := by simp [area, abs_mul]
      _ = |(n : ℝ) * M.area| := by rw [form_eq, div_mul_cancel₀ _ (area_pos M).ne']
      _ = (n.natAbs : ℝ) * M.area := by simp [abs_mul, abs_of_pos (area_pos M)]
  exact ⟨n.natAbs, ha, by rw [mul_conj']; exact_mod_cast area_eq⟩

end New

end SigmaFunction

/-!
## Points of the Weierstrass cubic and derivatives of ℘

* `New.deriv_derivWeierstrassP`: `℘'' = 6 ℘² - g₂/2` off the lattice.
-/

/-!
## Lattices with complex multiplication and their coordinates

* `New.CMLattice.translatedX`, `New.CMLattice.translatedY`: the coordinates
  `x = ℘(z + t) - ℘(t)` and `y = (℘'(z + t) - a₁ x) / 2`.
-/

section CMLatticeDefs

open _root_.Complex _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.ComplexConjugate _root_.NumberField

namespace New

/-! ### Taylor series -/

/-- The linear form ∑ c_i z_i, as a power series in the variables z_i. -/
def linearSeries {ι R : Type*} [Fintype ι] [CommSemiring R] (c : ι → R) : MvPowerSeries ι R :=
  ∑ i : ι, c i • MvPowerSeries.X i

/-! ### Lattices with complex multiplication -/

end New

end CMLatticeDefs

/-!
## The invariants g₂, g₃, Δ and lattices with given invariants

* `New.weierstrass_disc_ne_zero`: g₂³ − 27 g₃² ≠ 0, because Δ has no zero.
-/

section LatticeInvariants

open _root_.UpperHalfPlane _root_.ModularForm _root_.ModularFormClass _root_.EisensteinSeries _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.Real _root_.Complex
open scoped _root_.MatrixGroups

namespace New

/-- The area of the period parallelogram is |ω₂|²·|Im(ω₁/ω₂)|. -/
lemma area_eq_norm_sq_mul_abs_im (L : PeriodPair) :
    L.area = ‖L.ω₂‖ ^ 2 * |(L.ω₁ * L.ω₂⁻¹).im| := by
  have hω₂ : normSq L.ω₂ ≠ 0 := normSq_eq_zero.not.2 (L.indep.ne_zero 1)
  have h_im : -((starRingEnd ℂ) L.ω₁ * L.ω₂).im = normSq L.ω₂ * (L.ω₁ * L.ω₂⁻¹).im := by
    simp only [mul_im, conj_re, conj_im, inv_re, inv_im]
    field
  rw [area, ← abs_neg, h_im, abs_mul, abs_of_nonneg (normSq_nonneg L.ω₂), normSq_eq_norm_sq]

/-- The special value ζ(6) = π⁶/945. -/
lemma riemannZeta_six_eq : riemannZeta 6 = π ^ 6 / 945 := by
  have h_bernoulli : bernoulli 6 = 42⁻¹ := by cbv
  have h_value := riemannZeta_two_mul_nat (k := 3) three_ne_zero
  norm_num [h_bernoulli, Nat.factorial] at h_value
  linear_combination h_value

/-- Every period lattice is a(ℤτ + ℤ) with a ≠ 0 and τ in the upper half plane: e enumerates it by
(m, n) ↦ a(mτ + n). The area of its period parallelogram (`PeriodPair.area`) is then |a|² Im τ. -/
lemma exists_lattice_eq_mul_tau (L : PeriodPair) :
    ∃ (a : ℂ) (τ : ℍ) (e : ℤ × ℤ ≃ L.lattice),
      (∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) ∧
      a ≠ 0 ∧
      L.area = ‖a‖ ^ 2 * τ.im := by
  have hω₂ : L.ω₂ ≠ 0 := L.indep.ne_zero 1
  -- Take `a = ω₂` and `τ = k ω₁ / ω₂`, the sign `k` chosen to make the imaginary part positive.
  obtain ⟨k, hk⟩ : ∃ k : ℤˣ, |(L.ω₁ * L.ω₂⁻¹).im| = ((k : ℤˣ) * L.ω₁ * L.ω₂⁻¹).im := by
    obtain h_pos | h_neg := abs_choice (L.ω₁ * L.ω₂⁻¹).im
    · exact ⟨1, by simpa using h_pos⟩
    · exact ⟨-1, by simpa [add_comm] using h_neg⟩
  let ratio : ℂ := (k : ℤˣ) * L.ω₁ * L.ω₂⁻¹
  have h_area : L.area = ‖L.ω₂‖ ^ 2 * ratio.im := by rw [area_eq_norm_sq_mul_abs_im, hk]
  have h_im : 0 < ratio.im :=
    pos_of_mul_pos_right ((area_pos L).trans_eq h_area) (sq_nonneg ‖L.ω₂‖)
  let e : ℤ × ℤ ≃ L.lattice := (k.mulLeft.prodCongr 1).trans L.latticeEquivProd.symm.toEquiv
  refine ⟨L.ω₂, ⟨ratio, h_im⟩, e, fun p ↦ ?_, hω₂, h_area⟩
  calc (e p : ℂ) = (k : ℤˣ) * p.1 * L.ω₁ + p.2 * L.ω₂ := by simp [e, latticeEquiv_symm_apply]
    _ = L.ω₂ * (p.1 * ratio + p.2) := by simp [ratio, field]

/-- If the lattice of L is a(ℤτ + ℤ), enumerated by e, then for k ≥ 3 the lattice sum `L.G k` of the
k-th inverse powers is 2ζ(k)E_k(τ)/aᵏ, where E_k is the normalised Eisenstein series of weight k. -/
lemma G_eq_riemannZeta_mul_eisenstein {L : PeriodPair} {a : ℂ} {τ : ℍ} {e : ℤ × ℤ ≃ L.lattice}
    (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) {k : ℕ} (hk : 3 ≤ k) :
    L.G k = 2 * riemannZeta k * E hk τ / a ^ k := by
  -- The sum over all pairs is `ζ(k)` times the sum over coprime pairs, which is `2 E_k`.
  have h_scale : L.G k = (a ^ k)⁻¹ * ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
    simp [_root_.PeriodPair.G, ← ((finTwoArrowEquiv ℤ).trans e).tsum_eq, h_enum, eisSummand, mul_pow, tsum_mul_left,
      mul_comm]
  rw [h_scale, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
    show E hk τ = 1 / 2 * eisensteinSeries (N := 1) 0 k τ from rfl]
  ring

/-- If the lattice of L is a(ℤτ + ℤ), enumerated by e, then g₂ = (2π/a)⁴ E₄(τ)/12, where E₄ is the
normalised Eisenstein series of weight 4. -/
lemma g₂_eq_eisenstein {L : PeriodPair} {a : ℂ} {τ : ℍ} {e : ℤ × ℤ ≃ L.lattice}
    (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) :
    L.g₂ = (2 * π / a) ^ 4 * E₄ τ / 12 := by
  have h_G : L.G 4 = 2 * riemannZeta 4 * E₄ τ / a ^ 4 :=
    G_eq_riemannZeta_mul_eisenstein h_enum (show 3 ≤ 4 by norm_num)
  rw [g₂, h_G, riemannZeta_four]
  ring

/-- If the lattice of L is a(ℤτ + ℤ), enumerated by e, then g₃ = (2π/a)⁶ E₆(τ)/216, where E₆ is the
normalised Eisenstein series of weight 6. -/
lemma g₃_eq_eisenstein {L : PeriodPair} {a : ℂ} {τ : ℍ} {e : ℤ × ℤ ≃ L.lattice}
    (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) :
    L.g₃ = (2 * π / a) ^ 6 * E₆ τ / 216 := by
  have h_G : L.G 6 = 2 * riemannZeta 6 * E₆ τ / a ^ 6 :=
    G_eq_riemannZeta_mul_eisenstein h_enum (show 3 ≤ 6 by norm_num)
  rw [g₃, h_G, riemannZeta_six_eq]
  ring

/-- If the lattice of L is a(ℤτ + ℤ), enumerated by e, then g₂³ − 27 g₃² = (2π/a)¹² Δ(τ), where Δ
is the modular discriminant. -/
lemma g₂_pow_three_sub_g₃_sq_eq_discriminant {L : PeriodPair} {a : ℂ} {τ : ℍ}
    {e : ℤ × ℤ ≃ L.lattice} (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = (2 * π / a) ^ 12 * discriminant τ := by
  -- The discriminant is `(E₄³ - E₆²) / 1728`.
  rw [g₂_eq_eisenstein h_enum, g₃_eq_eisenstein h_enum, discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

lemma weierstrass_disc_ne_zero (L : PeriodPair) : g₂ L ^ 3 - 27 * g₃ L ^ 2 ≠ 0 := by
  obtain ⟨a, τ, e, h_enum, ha, -⟩ := exists_lattice_eq_mul_tau L
  rw [g₂_pow_three_sub_g₃_sq_eq_discriminant h_enum]
  simp [ha, discriminant_ne_zero]

/-- For τ in the upper half plane and w ≠ 0 some period lattice has the invariants
g₂ = w⁴E₄(τ)/12 and g₃ = w⁶E₆(τ)/216. The proof uses the lattice (2π/w)(ℤτ + ℤ). -/
lemma exists_g₂_g₃_eq_pow_mul_eisenstein (τ : ℍ) {w : ℂ} (hw : w ≠ 0) :
    ∃ L : PeriodPair, g₂ L = w ^ 4 * E₄ τ / 12 ∧ g₃ L = w ^ 6 * E₆ τ / 216 := by
  have h_indep : LinearIndependent ℝ ![(τ : ℂ) * (2 * π / w), 2 * π / w] := by
    -- A relation `s τ c + t c = 0` with `c ≠ 0` gives `s τ + t = 0`; take imaginary parts.
    refine LinearIndependent.pair_iff.2 fun s t h_rel ↦ ?_
    have h_comb : s * (τ : ℂ) + t = 0 := by
      apply mul_right_cancel₀ (show (2 * π / w : ℂ) ≠ 0 by simp [hw])
      simp only [real_smul] at h_rel
      linear_combination h_rel
    have hs : s = 0 := by simpa [τ.im_ne_zero] using congrArg Complex.im h_comb
    exact ⟨hs, by simpa [hs] using h_comb⟩
  let L : PeriodPair := ⟨τ * (2 * π / w), 2 * π / w, h_indep⟩
  have h_enum (p : ℤ × ℤ) :
      (L.latticeEquivProd.symm.toEquiv p : ℂ) = 2 * π / w * (p.1 * τ + p.2) := by
    simp [L, latticeEquiv_symm_apply, field]
  exact ⟨L, by simp [g₂_eq_eisenstein h_enum, field], by simp [g₃_eq_eisenstein h_enum, field]⟩

/-- If a³ − 27b² ≠ 0 and E₄(τ)³·(a³ − 27b²) = (12a)³·Δ(τ) at a point τ of the upper half plane,
then some period lattice has g₂ = a and g₃ = b. -/
lemma exists_lattice_of_E₄_cube_mul_eq {a b : ℂ} {τ : ℍ} (h_ne : a ^ 3 - 27 * b ^ 2 ≠ 0)
    (h_disc : E₄ τ ^ 3 * (a ^ 3 - 27 * b ^ 2) = (12 * a) ^ 3 * discriminant τ) :
    ∃ L : PeriodPair, g₂ L = a ∧ g₃ L = b := by
  have hΔ : discriminant τ = (E₄ τ ^ 3 - E₆ τ ^ 2) / 1728 := discriminant_eq_E₄_cube_sub_E₆_sq τ
  by_cases hE : E₄ τ = 0
  · -- Then `a = 0`; scale so that `g₃ = b`.
    have ha : a = 0 := by simpa [hE, discriminant_ne_zero] using h_disc.symm
    have hb : b ≠ 0 := by simpa [ha] using h_ne
    have hE₆ : E₆ τ ≠ 0 := fun h_six ↦ discriminant_ne_zero τ (by simp [hΔ, hE, h_six])
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 6 = 216 * b / E₆ τ := IsSepClosed.exists_pow_nat_eq _ 6
    have hw_ne : w ≠ 0 := ne_zero_pow (n := 6) (by norm_num) (by simp [hw, hb, hE₆])
    obtain ⟨L, h₂, h₃⟩ := exists_g₂_g₃_eq_pow_mul_eisenstein τ hw_ne
    exact ⟨L, by simp [h₂, hE, ha], by simp [h₃, hw, field]⟩
  · -- Scale by `c` so that `g₂ = a`; then `g₃ = ± b`, and `c * I` changes the sign of `g₃` only.
    have ha : a ≠ 0 := fun ha_zero ↦
      mul_ne_zero (pow_ne_zero 3 hE) h_ne (by simpa [ha_zero] using h_disc)
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 4 = 12 * a / E₄ τ := IsSepClosed.exists_pow_nat_eq _ 4
    have hc_ne : c ≠ 0 := ne_zero_pow (n := 4) (by norm_num) (by simp [hc, ha, hE])
    have h_g₂ : c ^ 4 * E₄ τ / 12 = a := by simp [hc, field]
    -- Both `(g₂, g₃)` and `(a, b)` satisfy `g₂³ : (g₂³ - 27 g₃²) = E₄³ : 12³ Δ`, so the two `g₃`
    -- have equal squares.
    have h_sq : (c ^ 6 * E₆ τ / 216) ^ 2 = b ^ 2 := by
      have h_twelve : (c ^ 4) ^ 3 * E₄ τ ^ 3 = (12 * a) ^ 3 := by simp [hc, field]
      apply mul_right_cancel₀ (pow_ne_zero 3 hE)
      linear_combination (E₆ τ ^ 2 / 216 ^ 2) * h_twelve +
        (1728 * (12 * a) ^ 3 / 216 ^ 2) * hΔ + (1728 / 216 ^ 2) * h_disc
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h_sq with h_pos | h_neg
    · obtain ⟨L, h₂, h₃⟩ := exists_g₂_g₃_eq_pow_mul_eisenstein τ hc_ne
      exact ⟨L, h₂.trans h_g₂, h₃.trans h_pos⟩
    · obtain ⟨L, h₂, h₃⟩ :=
        exists_g₂_g₃_eq_pow_mul_eisenstein τ (mul_ne_zero hc_ne Complex.I_ne_zero)
      refine ⟨L, by simpa [mul_pow, h_g₂] using h₂, ?_⟩
      rw [h₃, mul_pow, show Complex.I ^ 6 = -1 by norm_num [pow_succ]]
      linear_combination -h_neg

/-- A modular form `g` of weight 12 for the full modular group (`𝒮ℒ`, the image of SL₂(ℤ) in
GL₂(ℝ)) that tends to 1 at the cusp `i∞` has a zero in the upper half plane. -/
lemma exists_eq_zero_of_weight_twelve_of_tendsto_one (g : ModularForm 𝒮ℒ 12)
    (h_lim : Filter.Tendsto g atImInfty (nhds 1)) : ∃ τ : ℍ, g τ = 0 := by
  -- Otherwise `g⁻¹` is a modular form of weight `-12`, hence zero: absurd.
  by_contra! h_ne
  have h_slash (γ : SL(2, ℤ)) :
      (fun τ ↦ (g τ)⁻¹) ∣[(-12 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ = fun τ ↦ (g τ)⁻¹ := by
    simp [slash_def, UpperHalfPlane.σ, SlashInvariantForm.slash_action_eqn'' g]
  have h_bdd : IsBoundedAtImInfty fun τ ↦ (g τ)⁻¹ := (h_lim.inv₀ one_ne_zero).isBigO_one ℝ
  let g_inv : ModularForm 𝒮ℒ (-12) :=
    { toFun := fun τ ↦ (g τ)⁻¹
      slash_action_eq' := Set.forall_mem_range.2 h_slash
      holo' := g.holo'.inv h_ne
      bdd_at_cusps' := fun hc ↦
        (OnePoint.isBoundedAt_iff_forall_SL2Z hc).2 fun γ _ ↦ by rwa [← h_slash γ] at h_bdd }
  exact inv_ne_zero (h_ne UpperHalfPlane.I)
    (congrFun (levelOne_neg_weight_eq_zero (by norm_num) g_inv) UpperHalfPlane.I)

/-- The Eisenstein series E₄ tends to 1 at the cusp i∞. -/
lemma tendsto_E₄_atImInfty : Filter.Tendsto E₄ atImInfty (nhds 1) := by
  have hE : Filter.Tendsto E₄ atImInfty (nhds (valueAtInfty E₄)) :=
    tendsto_sub_nhds_zero_iff.1 (IsZeroAtImInfty.of_exp_decay (exp_decay_sub_atImInfty' E₄))
  -- The value at the cusp is the constant term 1 of the `q`-expansion with period 1.
  have h_one : (qExpansion 1 E₄).coeff 0 = 1 :=
    E_qExpansion_coeff_zero (show 3 ≤ 4 by norm_num) (show Even 4 by decide)
  rwa [← h_one, qExpansion_coeff_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)]

/-- For complex numbers a, b with a³ − 27b² ≠ 0 there is a period lattice L with Weierstrass
invariants g₂(L) = a and g₃(L) = b.
This is the existence part of the uniformisation theorem for elliptic curves over ℂ. -/
lemma exists_lattice_of_g₂_g₃ {a b : ℂ} (h_ne : a ^ 3 - 27 * b ^ 2 ≠ 0) :
    ∃ L : PeriodPair, g₂ L = a ∧ g₃ L = b := by
  -- The form `g = E₄³ - c Δ` of weight 12, with `c = (12 a)³ / (a³ - 27 b²)`, tends to 1 at the
  -- cusp, so it has a zero `τ`; a suitable multiple of `ℤ τ + ℤ` then has both invariants.
  let c : ℂ := (12 * a) ^ 3 / (a ^ 3 - 27 * b ^ 2)
  let E₄_cube : ModularForm 𝒮ℒ 12 := E₄.pow 3
  let g : ModularForm 𝒮ℒ 12 := E₄_cube - c • modularForm CuspForm.discriminant
  have g_apply (τ : ℍ) : g τ = E₄ τ ^ 3 - c * discriminant τ := by simp [g, E₄_cube, (coe_pow)]
  obtain ⟨τ, h_zero⟩ : ∃ τ : ℍ, g τ = 0 := exists_eq_zero_of_weight_twelve_of_tendsto_one g <| by
    simpa [funext g_apply] using
      (tendsto_E₄_atImInfty.pow 3).sub (discriminant_isZeroAtImInfty.const_mul c)
  have h_disc : E₄ τ ^ 3 * (a ^ 3 - 27 * b ^ 2) = (12 * a) ^ 3 * discriminant τ := by
    rw [g_apply, sub_eq_zero] at h_zero
    rw [h_zero, mul_right_comm, div_mul_cancel₀ _ h_ne]
  exact exists_lattice_of_E₄_cube_mul_eq h_ne h_disc

end New

end LatticeInvariants

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.KroneckerLimit
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kronecker's first limit formula

`New.kronecker_limit` computes the first two terms at `s = 1` of the Epstein zeta function of a
lattice in `ℂ`, in terms of its area and of the discriminant `g₂³ - 27 g₃²`. The Epstein function is
not continued analytically: only real `s` with `1 < s < 2` occur, and a right derivative at `1`.

For the lattice `ℤ τ + ℤ`, each row `∑ n, |m τ + n|^(-2s)` with `m ≥ 1` is compared with the
integral `∫ |m τ + t|^(-2s) dt` (`New.hasSum_shiftedTerm`). The errors `New.meanError` sum to a
function continuous on `[1, 2]`, the integrals to a multiple of `ζ(2s - 1)`, which has a simple pole
at 1. At `s = 1` the cotangent series expresses the errors through `log |∏ (1 - q ^ n)|`
(`New.tsum_meanError_one`).

Notions from other files:
* `PeriodPair.area`: The area |Im(ω̄₁ω₂)| of the fundamental parallelogram spanned by the periods
  ω₁, ω₂ of a period pair.

## Relation to the literature

Known result: Kronecker's first limit formula. Here the real limit from the right is proved for any
lattice and stated with the discriminant. Rows are compared with integrals by the mean value
theorem. Source: C. L. Siegel, Lectures on Advanced Analytic Number Theory (1961), Chapter I,
Theorem 1; for a proof of this shape, F. Chamizo, A simple evaluation of a theta value, the
Kronecker limit formula and a formula of Ramanujan, Ramanujan J. (2022), Prop. 3.1.
-/

open _root_.Complex _root_.GRHReadable.Nat _root_.Nat _root_.Equiv _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Set _root_.Set _root_.Equiv.Set _root_.Real _root_.Function _root_.Function.Periodic _root_.ModularForm _root_.intervalIntegral

/-- The series `∑ m^(-s)` for real `s > 1`, in terms of the entire function `riemannZeta₀`, which is
`ζ(s) - 1 / (s - 1)` for `s ≠ 1`. -/
lemma New.hasSum_pnat_rpow_neg (s : ℝ) (hs : 1 < s) :
    HasSum (fun m : ℕ+ ↦ (m : ℝ) ^ (-s)) ((s - 1)⁻¹ + (riemannZeta₀ s).re) := by
  have h_pnat : HasSum (fun m : ℕ+ ↦ LSeries.term 1 s m) (riemannZeta s) :=
    hasSum_pnat_iff.mpr (by simpa [LSeriesHasSum] using LSeriesHasSum_one (s := s) (by simpa))
  -- take real parts, with `ζ s = 1 / (s - 1) + riemannZeta₀ s`
  simpa [riemannZeta_eq_inv_sub_add, hs.ne', ← rpow_neg, ← ofReal_natCast, comp_def,
    ← ofReal_cpow, normSq] using hasSum_re h_pnat

/-- For `a > 2`, `|a - b| ≤ 1` and `1 ≤ s ≤ 2`, the values of `t ↦ t^(-2s)` at `a` and `b` differ
by at most `4 (a / 2)^(-3)`, by the mean value theorem. -/
lemma New.norm_rpow_sub_rpow_le {a b s : ℝ} (ha : 2 < a) (hab : |a - b| ≤ 1) (hs : s ∈ Icc 1 2) :
    ‖a ^ (-2 * s) - b ^ (-2 * s)‖ ≤ 4 * (2⁻¹ * a) ^ (-3 : ℝ) := by
  obtain ⟨hs_one, hs_two⟩ := hs
  have h_pos (t : ℝ) (ht : t ∈ Ici (2⁻¹ * a)) : 0 < t := by linarith [mem_Ici.1 ht]
  have h_deriv (t : ℝ) (ht : t ∈ Ici (2⁻¹ * a)) :
      ‖-2 * s * t ^ (-2 * s - 1)‖ ≤ 4 * (2⁻¹ * a) ^ (-3 : ℝ) := by
    have h_pow : t ^ (-2 * s - 1) ≤ (2⁻¹ * a) ^ (-3 : ℝ) :=
      (rpow_le_rpow_of_nonpos (by linarith) ht (by linarith)).trans
        (rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    rw [norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos (h_pos t ht) _)]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) h_pow
      (rpow_pos_of_pos (h_pos t ht) _).le (by norm_num)
  have hb_mem : b ∈ Ici (2⁻¹ * a) := mem_Ici.2 (by linarith [le_abs_self (a - b)])
  calc ‖a ^ (-2 * s) - b ^ (-2 * s)‖
    _ ≤ 4 * (2⁻¹ * a) ^ (-3 : ℝ) * ‖a - b‖ :=
      (convex_Ici (2⁻¹ * a)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t ↦ t ^ (-2 * s))
        (fun t ht ↦ (hasDerivAt_rpow_const (.inl (h_pos t ht).ne')).hasDerivWithinAt) h_deriv
        hb_mem (mem_Ici.2 (by linarith))
    _ ≤ 4 * (2⁻¹ * a) ^ (-3 : ℝ) := mul_le_of_le_one_right (by positivity) hab

/-- The factor `√π Γ(s - 1/2) / Γ(s) * y^(1 - 2s)`. For `s > 1/2` it is the value of Euler's beta
integral `∫ |z + t|^(-2s) dt` over the real line when `im z = y > 0`. -/
noncomputable def New.betaFactor (y s : ℝ) : ℝ :=
  √π * Real.Gamma (s - 1 / 2) / Real.Gamma s * y ^ (1 - 2 * s)

lemma New.betaFactor_one (y : ℝ) : betaFactor y 1 = π / y := by
  norm_num [betaFactor, Real.Gamma_one_half_eq, rpow_neg_one, pi_pos.le, div_eq_mul_inv]

/-- The derivative at `s = 1` of the value `√π Γ(s - 1/2) / Γ(s) * y^(1 - 2s)` of Euler's beta
integral; the Euler constants from `Γ'(1/2)` and `Γ'(1)` cancel. -/
lemma New.hasDerivAt_betaFactor {y : ℝ} (hy : 0 < y) :
    HasDerivAt (betaFactor y) (-2 * π / y * (Real.log 2 + Real.log y)) 1 := by
  have hΓ : HasDerivAt (fun s : ℝ ↦ Real.Gamma (s - 1 / 2))
      (-√π * (eulerMascheroniConstant + 2 * Real.log 2)) 1 :=
    HasDerivAt.comp_sub_const 1 (1 / 2) (by simpa only [sub_half] using
      Real.hasDerivAt_Gamma_one_half)
  have h_pow : HasDerivAt (fun x : ℝ ↦ y ^ (1 - 2 * x)) (Real.log y * -2 * y ^ ((1 : ℝ) - 2 * 1))
    1 := ((hasDerivAt_const_mul (x := 1) 2).const_sub 1).const_rpow hy
  unfold betaFactor
  refine (((hΓ.const_mul √π).div hasDerivAt_Gamma_one (by simp)).mul h_pow).congr_deriv ?_
  norm_num [Real.Gamma_one_half_eq, rpow_neg_one, ← mul_assoc, Real.mul_self_sqrt, pi_pos.le]
  field

/-- The powers `q^(j+1)` of `q = exp (2 π i (x + i y))` have modulus less than one for `y > 0`. -/
lemma New.norm_eta_q_lt_one {x y : ℝ} (hy : 0 < y) (j : ℕ) : ‖eta_q j ⟨x, y⟩‖ < 1 := by
  simp [pow_lt_one₀, norm_qParam_lt_one, hy]

/-- For `y > 0` and `q = exp (2 π i (x + i y))`, so that `eta_q m ⟨x, y⟩ = q^(m+1)`, the double
series `∑ q^((m+1)(j+1)) / (m+1)` converges absolutely, and it is minus a logarithm of
`∏ (1 - q^(j+1))`. -/
lemma New.tprod_one_sub_eta_q {x y : ℝ} (hy : 0 < y) :
    let c (m j : ℕ) : ℂ := eta_q m ⟨x, y⟩ ^ j.succ / ofReal m.succ
    Summable (uncurry c) ∧ ∏' j : ℕ, (1 - eta_q j ⟨x, y⟩) = cexp (-∑' m : ℕ, ∑' j : ℕ, c m j) := by
  intro c
  have hc : Summable (uncurry c) := by
    refine .of_norm_bounded ((summable_prod_mul_pow 0
      (norm_eta_q_lt_one (x := x) hy 0)).norm.comp_injective
        (succPNat_injective.prodMap succPNat_injective)) ?_
    simp [c, pow_mul, -cast_add]
    bound -- termwise: dividing by `m + 1` does not increase the modulus
  have h_log (j : ℕ) : ∑' m : ℕ, c m j = -Complex.log (1 - eta_q j ⟨x, y⟩) := by
    simp [c, (hasSum_taylorSeries_neg_log' (norm_eta_q_lt_one hy _)).tsum_eq, pow_right_comm]
  have h_sum : HasSum (fun j : ℕ ↦ Complex.log (1 - eta_q j ⟨x, y⟩))
      (-∑' m : ℕ, ∑' j : ℕ, c m j) := by
    rw [← hc.tsum_comm]
    exact hc.prod_symm.prod.hasSum.neg.congr_fun (by simp [h_log])
  exact ⟨hc, (hasProd_of_hasSum_log (one_sub_eta_q_ne_zero · hy) h_sum).tprod_eq⟩

/-- For `τ = x + i y` with `y > 0`, the series `∑ |m τ + n| ^ r` over `(m, n) ∈ ℤ²` converges for
`r < -2`; its term at `(0, 0)` is `0` in Lean. -/
lemma New.summable_norm_mul_add_rpow {x y r : ℝ} (hy : 0 < y) (hr : r < -2) :
    Summable fun p : ℤ × ℤ ↦ ‖p.1 * (⟨x, y⟩ : ℂ) + p.2‖ ^ r := by
  have h_vec : Summable fun v : Fin 2 → ℤ ↦ ‖v 0 * (⟨x, y⟩ : ℂ) + v 1‖ ^ (- -r) :=
    .of_nonneg_of_le (fun _ ↦ by positivity)
      (EisensteinSeries.summand_bound ⟨⟨x, y⟩, hy⟩ (by linarith))
      ((EisensteinSeries.summable_one_div_norm_rpow (by linarith)).mul_left _)
  simpa [comp_def] using (finTwoArrowEquiv ℤ).symm.summable_iff.2 h_vec

/-- The term `|m τ + n + u|^(-2s)`, for `τ = x + i y`, `p = (m, n)` and a real shift `u`. -/
noncomputable def New.shiftedTerm (x y : ℝ) (p : ℕ+ × ℤ) (s u : ℝ) : ℝ :=
  ‖p.1 * (⟨x, y⟩ : ℂ) + (ofReal u + p.2)‖ ^ (-2 * s)

/-- The term `|m τ + n|^(-2s)` minus the mean of `|m τ + n + u|^(-2s)` over `u ∈ [0, 1]`, for
`τ = x + i y` and `p = (m, n)`. -/
noncomputable def New.meanError (x y : ℝ) (p : ℕ+ × ℤ) (s : ℝ) : ℝ :=
  ∫ u in 0..1, shiftedTerm x y p s 0 - shiftedTerm x y p s u

lemma New.continuous_uncurry_shiftedTerm {x y : ℝ} (hy : 0 < y) (p : ℕ+ × ℤ) :
    Continuous (uncurry (shiftedTerm x y p)) :=
  .rpow (by fun_prop) (by fun_prop) fun _ ↦ .inl ((im_le_norm _).trans_lt' (by simpa)).ne'

lemma New.continuous_meanError {x y : ℝ} (hy : 0 < y) (p : ℕ+ × ℤ) :
    Continuous (meanError x y p) := by
  have := continuous_uncurry_shiftedTerm (x := x) hy p
  unfold meanError
  fun_prop

/-- The series of the errors `meanError x y p s` converges uniformly for `s ∈ [1, 2]`. -/
lemma New.tendstoUniformlyOn_sum_meanError {x y : ℝ} (hy : 0 < y) :
    TendstoUniformlyOn (fun (A : Finset (ℕ+ × ℤ)) (s : ℝ) ↦ ∑ p ∈ A, meanError x y p s)
      (fun s : ℝ ↦ ∑' p : ℕ+ × ℤ, meanError x y p s) .atTop (Icc 1 2) := by
  -- When `|m τ + n| > 2` (all but finitely many terms), the error is at most
  -- `4 (|m τ + n| / 2)^(-3)`.
  let w (p : ℕ+ × ℤ) (u : ℝ) : ℝ := ‖p.1 * (⟨x, y⟩ : ℂ) + (ofReal u + p.2)‖
  have h_major : Summable fun p : ℕ+ × ℤ ↦ (2⁻¹ * w p 0) ^ (-3 : ℝ) := by
    simpa [w, mul_pow] using ((summable_norm_mul_add_rpow hy (r := -3) (by norm_num)).comp_injective
      ((cast_injective.comp PNat.coe_injective).prodMap injective_id)).mul_right _
  have h_bound (p : ℕ+ × ℤ) (hp : (2⁻¹ * w p 0) ^ (-3 : ℝ) < 1) (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) :
      ‖meanError x y p s‖ ≤ 4 * (2⁻¹ * w p 0) ^ (-3 : ℝ) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    have h_far : 2 < w p 0 := by
      have h_pos : 0 < w p 0 := (im_le_norm _).trans_lt' (by simpa)
      by_contra h_near
      exact hp.not_ge (one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (by linarith)
        (by norm_num))
    have h_close : |w p 0 - w p u| ≤ 1 :=
      (abs_norm_sub_norm_le _ _).trans (by simpa using (by grind [abs_le] : |u| ≤ 1))
    exact norm_rpow_sub_rpow_le h_far h_close hs
  exact tendstoUniformlyOn_tsum_of_cofinite_eventually ((h_major.mul_left 4).mul_right _)
    ((h_major.tendsto_cofinite_zero.eventually_lt_const one_pos).mono h_bound)

lemma New.summable_meanError {x y s : ℝ} (hy : 0 < y) (hs : s ∈ Icc (1 : ℝ) 2) :
    Summable fun p : ℕ+ × ℤ ↦ meanError x y p s :=
  HasSum.summable ((tendstoUniformlyOn_sum_meanError hy).tendsto_at hs)

lemma New.continuousOn_tsum_meanError {x y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun s : ℝ ↦ ∑' p : ℕ+ × ℤ, meanError x y p s) (Icc 1 2) :=
  (tendstoUniformlyOn_sum_meanError hy).continuousOn (.of_forall fun _ ↦
    (continuous_finsetSum _ fun p _ ↦ continuous_meanError hy p).continuousOn)

/-- Euler's beta integral along the row `m`: `∫ |m τ + t|^(-2s) dt` over the real line, where
`τ = x + i y`; it equals `betaFactor y s * m ^ (1 - 2s)`. -/
lemma New.integral_shiftedTerm {x y s : ℝ} (hy : 0 < y) (hs : 1 / 2 < s) (m : ℕ+) :
    ∫ t : ℝ, shiftedTerm x y (m, 0) s t = betaFactor y s * m ^ (1 - 2 * s) := by
  have : 0 < s := by linarith
  have : 0 < s - 1 / 2 := by linarith
  let z : ℂ := m * ⟨x, y⟩
  have hz_im : z.im = m * y := by simp [z]
  calc ∫ t : ℝ, shiftedTerm x y (m, 0) s t
    _ = ∫ t : ℝ, (ENNReal.ofReal (‖z + t‖ ^ (-2 * s))).toReal := by
      simp [shiftedTerm, z, rpow_nonneg]
    _ = (∫⁻ t : ℝ, ENNReal.ofReal (‖z + t‖ ^ (-2 * s))).toReal :=
      integral_toReal (by fun_prop) (by simp)
    _ = √π * Real.Gamma (s - 1 / 2) / Real.Gamma s * z.im ^ (-(2 * s - 1)) := by
      have hz_pos : 0 < z.im := by simpa [hz_im] using hy
      rw [lintegral_norm_add_rpow z hz_pos hs, ENNReal.toReal_ofReal (by positivity)]
    _ = betaFactor y s * m ^ (1 - 2 * s) := by
      rw [hz_im, neg_sub, mul_rpow (by positivity) hy.le, betaFactor]
      ring

/-- The row `∑ n, |m τ + n|^(-2s)` (for `τ = x + i y`) is the sum of its errors
`meanError x y (m, n) s` plus the beta integral `betaFactor y s * m ^ (1 - 2s)`. -/
lemma New.hasSum_shiftedTerm {x y s : ℝ} (hy : 0 < y) (hs : s ∈ Icc (1 : ℝ) 2) (m : ℕ+) :
    HasSum (fun n : ℤ ↦ shiftedTerm x y (m, n) s 0)
      (∑' n : ℤ, meanError x y (m, n) s + betaFactor y s * m ^ (1 - 2 * s)) := by
  -- Cutting `ℝ` into unit intervals turns the beta integral into the sum of the means.
  have hs_half : 1 / 2 < s := one_half_lt_one.trans_le hs.1
  -- the integral is nonzero, so the integrand is integrable
  have h_integrable : Integrable (shiftedTerm x y (m, 0) s) := by
    refine .of_integral_ne_zero ((integral_shiftedTerm hy hs_half m).trans_ne ?_)
    have : 0 < s - 1 / 2 := sub_pos.2 hs_half
    have : 0 < s := by linarith
    unfold betaFactor
    positivity
  have h_cut : HasSum (fun n : ℤ ↦ ∫ u in 0..1, shiftedTerm x y (m, n) s u)
      (betaFactor y s * m ^ (1 - 2 * s)) := by
    rw [← integral_shiftedTerm hy hs_half m]
    simpa [shiftedTerm] using h_integrable.hasSum_intervalIntegral_comp_add_int
  refine (((summable_meanError hy hs).prod_factor m).hasSum.add h_cut).congr_fun fun n ↦ ?_
  rw [meanError, intervalIntegral.integral_sub intervalIntegrable_const
    (((continuous_uncurry_shiftedTerm hy (m, n)).uncurry_left s).intervalIntegrable 0 1)]
  simp

/-- Let `τ = x + i y` with `y > 0`, and fix the row `m + 1`. The errors `meanError x y (m + 1, n) 1`
are `|(m+1) τ + n|^(-2)` minus the mean of `|(m+1) τ + n + u|^(-2)` over `u ∈ [0, 1]`. Their sum
over `n : ℤ` is `2 π / y` times the real part of `∑ j, q^((m+1)(j+1)) / (m+1)`, where
`q = exp (2 π i τ)`, so that `eta_q m τ = q^(m+1)`. -/
lemma New.tsum_meanError_row_one {x y : ℝ} (hy : 0 < y) (m : ℕ) :
    ∑' n : ℤ, meanError x y (m.succPNat, n) 1 =
      2 * π / y * (∑' j : ℕ, eta_q m ⟨x, y⟩ ^ j.succ / ofReal m.succ).re := by
  -- For `z = (m+1) τ`, `im (1 / (z - n) + 1 / (z + n)) = -im z * (|z - n|⁻² + |z + n|⁻²)`, so
  -- `-im z` times the row is the imaginary part of the partial fractions of `π cot (π z)`.
  let z : UpperHalfPlane := ⟨m.succ * ⟨x, y⟩, by simpa [-cast_add]⟩
  let F (n : ℤ) : ℝ := shiftedTerm x y (m.succPNat, n) 1 0
  let S : ℝ := ∑' n : ℤ, meanError x y (m.succPNat, n) 1
  have h_row : HasSum F (S + π / y * m.succPNat ^ (1 - 2 * 1 : ℝ)) := by
    rw [← betaFactor_one]
    exact hasSum_shiftedTerm hy (by simp) m.succPNat
  have h_pairs : HasSum (fun n : ℕ ↦ F ↑(n + 1) + F (-↑(n + 1)))
      (S + π / y * m.succPNat ^ (1 - 2 * 1 : ℝ) - F 0) := by
    simpa [sub_eq_add_neg] using (hasSum_nat_add_iff' 1).2 h_row.nat_add_neg
  have h_im (n : ℕ) : (cotTerm z n).im = -m.succ * y * (F ↑(n + 1) + F (-↑(n + 1))) := by
    simp [z, F, shiftedTerm, Complex.sq_norm, normSq]
    ring
  have h_sum : (∑' n : ℕ, cotTerm z n).im =
      -m.succ * y * (S + π / y * m.succPNat ^ (1 - 2 * 1 : ℝ) - F 0) := by
    rw [im_tsum (summable_cotTerm z.coe_mem_integerComplement)]
    exact ((h_pairs.mul_left (-m.succ * y)).congr_fun h_im).tsum_eq
  -- Compare with the `q`-expansion of the cotangent: the terms `n = 0` cancel, and the constant
  -- term `-π` is `-im z` times the integral `π / (y (m+1))`.
  rw [← cot_series_rep' z.coe_mem_integerComplement, pi_mul_cot_pi_q_exp] at h_sum
  have hm_norm : ‖(m : ℂ) + 1‖ = m + 1 := by norm_cast
  have hτ_pos : 0 < ‖(⟨x, y⟩ : ℂ)‖ := hy.trans_le (im_le_norm ⟨x, y⟩)
  let Q : ℝ := (∑' j : ℕ, eta_q m ⟨x, y⟩ ^ j).re
  have h_key : π - 2 * π * Q + y / ((m + 1) * ‖(⟨x, y⟩ : ℂ)‖ ^ 2) =
      -(m + 1) * y * (S + π / (y * (m + 1)) - 1 / ((m + 1) * ‖(⟨x, y⟩ : ℂ)‖) ^ 2) := by
    clear_value S
    norm_num [z, F, shiftedTerm, ← mul_assoc, ← eta_q_eq_cexp, rpow_neg_one, normSq_eq_norm_sq,
      -ofReal_add, hm_norm] at h_sum
    linear_combination (norm := field) h_sum
  rw [show (∑' j : ℕ, eta_q m ⟨x, y⟩ ^ j.succ / ofReal m.succ).re = (Q - 1) / (m + 1) by
    norm_num [Q, tsum_div_const, geom_series_succ _ (norm_eta_q_lt_one hy m), -ofReal_add]]
  linear_combination (norm := field) ((m + 1) * y)⁻¹ * h_key

/-- At `s = 1` the errors sum to `-2 π / y * log |∏ (1 - q^(j+1))|`, `q = exp (2 π i τ)`,
`τ = x + i y`; the errors are `meanError x y p 1` summed over `p : ℕ+ × ℤ`. -/
lemma New.tsum_meanError_one {x y : ℝ} (hy : 0 < y) :
    ∑' p : ℕ+ × ℤ, meanError x y p 1 =
      -2 * π / y * Real.log ‖∏' j : ℕ, (1 - eta_q j ⟨x, y⟩)‖ := by
  let c (m j : ℕ) : ℂ := eta_q m ⟨x, y⟩ ^ j.succ / ofReal m.succ
  obtain ⟨hc, h_prod⟩ := tprod_one_sub_eta_q (x := x) hy
  have h_rows : HasSum (fun m : ℕ+ ↦ ∑' n : ℤ, meanError x y (m, n) 1)
      (2 * π / y * (∑' m : ℕ, ∑' j : ℕ, c m j).re) :=
    pnatEquivNat.symm.hasSum_iff.1
      (((hasSum_re hc.prod.hasSum).mul_left _).congr_fun (tsum_meanError_row_one hy))
  rw [(summable_meanError hy (by simp)).tsum_prod, h_rows.tsum_eq, h_prod, norm_exp, Real.log_exp,
    neg_re]
  ring

/-- The part of `∑ |m τ + n|^(-2s)`, `τ = x + i y`, without a pole at `s = 1`. For `1 < s < 2` it
is the sum minus `betaFactor y s / (s - 1)` (`New.sub_one_mul_tsum_norm_mul_add_rpow`). -/
noncomputable def New.regularPart (x y s : ℝ) : ℝ :=
  2 * (∑' p : ℕ+ × ℤ, meanError x y p s + (2 * s - 1)⁻¹ + (riemannZeta₀ (2 * s)).re +
    betaFactor y s * (riemannZeta₀ (2 * s - 1)).re)

/-- The regular part of the sum is continuous from the right at `s = 1`. -/
lemma New.continuousWithinAt_regularPart {x y : ℝ} (hy : 0 < y) :
    ContinuousWithinAt (regularPart x y) (Ioi 1) 1 := by
  have h_error : ContinuousWithinAt (fun s : ℝ ↦ ∑' p : ℕ+ × ℤ, meanError x y p s) (Ioi 1) 1 :=
    (continuousOn_tsum_meanError hy 1 (by simp)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT one_lt_two)
  have h_beta : ContinuousAt (betaFactor y) 1 := (hasDerivAt_betaFactor hy).continuousAt
  have h_zeta : Continuous riemannZeta₀ := differentiable_riemannZeta₀.continuous
  unfold regularPart
  fun_prop (disch := norm_num)

lemma New.regularPart_one {x y : ℝ} (hy : 0 < y) :
    regularPart x y 1 = 2 * (-2 * π / y * Real.log ‖∏' j : ℕ, (1 - eta_q j ⟨x, y⟩)‖ + π ^ 2 / 6 +
      π / y * eulerMascheroniConstant) := by
  norm_num [regularPart, tsum_meanError_one hy, betaFactor_one, riemannZeta₀, riemannZeta_two, sq]

/-- Let `τ = x + iy` with `y > 0`, and let `1 < s < 2`. The sum `∑ |m τ + n|^(-2s)` over `ℤ²` is
`regularPart x y s + betaFactor y s / (s - 1)`, where
`betaFactor y s = √π Γ(s - 1/2) / Γ(s) * y^(1 - 2s)` and `regularPart` is the part without a pole at
`s = 1`; the equation is stated multiplied by `s - 1`. -/
lemma New.sub_one_mul_tsum_norm_mul_add_rpow {x y s : ℝ} (hy : 0 < y) (hs : s ∈ Ioo (1 : ℝ) 2) :
    (s - 1) * ∑' p : ℤ × ℤ, ‖p.1 * (⟨x, y⟩ : ℂ) + p.2‖ ^ (-2 * s) =
      (s - 1) * regularPart x y s + betaFactor y s := by
  -- Sum by rows: the row `0` is `2 ζ(2s)` (its term `n = 0` is `0 ^ (-2s) = 0`), and the rows
  -- `m` and `-m` are equal.
  obtain ⟨hs_one, hs_two⟩ := hs
  have hs_mem : s ∈ Icc 1 2 := ⟨hs_one.le, hs_two.le⟩
  let f (p : ℤ × ℤ) : ℝ := ‖p.1 * (⟨x, y⟩ : ℂ) + p.2‖ ^ (-2 * s)
  have hf : Summable f := summable_norm_mul_add_rpow hy (by linarith)
  have h_row_zero : ∑' n : ℤ, f (0, n) = 2 * ((2 * s - 1)⁻¹ + (riemannZeta₀ (2 * s)).re) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun n ↦ by simp [f]) (hf.prod_factor 0)]
    simp [f, (hasSum_pnat_rpow_neg (2 * s) (by linarith)).tsum_eq, (one_pos.trans hs_one).ne',
      mul_add]
  have h_rows_pos : HasSum (fun m : ℕ+ ↦ ∑' n : ℤ, f (m, n))
      (∑' p : ℕ+ × ℤ, meanError x y p s +
        betaFactor y s * ((2 * s - 1 - 1)⁻¹ + (riemannZeta₀ (2 * s - 1)).re)) := by
    have h_zeta : HasSum (fun m : ℕ+ ↦ (m : ℝ) ^ (-(2 * s - 1)))
        ((2 * s - 1 - 1)⁻¹ + (riemannZeta₀ (2 * s - 1)).re) := by
      exact_mod_cast hasSum_pnat_rpow_neg (2 * s - 1) (by linarith)
    rw [(summable_meanError hy hs_mem).tsum_prod]
    refine ((summable_meanError hy hs_mem).prod.hasSum.add
      (h_zeta.mul_left (betaFactor y s))).congr_fun fun m ↦ ?_
    simpa [f, shiftedTerm] using (hasSum_shiftedTerm hy hs_mem m).tsum_eq
  have h_even : Function.Even fun m : ℤ ↦ ∑' n : ℤ, f (m, n) :=
    fun m ↦ (tsum_comp_neg _).symm.trans (by simp [f, norm_neg_add])
  rw [hf.tsum_prod, tsum_int_eq_zero_add_two_mul_tsum_pnat h_even hf.prod, h_row_zero,
    h_rows_pos.tsum_eq, show 2 * s - 1 - 1 = 2 * (s - 1) by ring, regularPart, two_smul]
  field [sub_ne_zero.2 hs_one.ne']

/-- **Kronecker's first limit formula.** Let `L` be a lattice of area `A` and discriminant
`Δ = g₂³ - 27 g₃²`, and let `k > 0`. There is a real function `F` with (a) `F 1 = π k`, (b) right
derivative `F 1 * (2 γ - log (A / (k π²)) - (log |Δ|) / 6)` at `1`, `γ` being Euler's constant, and
(c) `F s = (s - 1) ∑ (|l|² / (k A))^(-s)` for `1 < s < 2`. The sum is over all `l` in the lattice;
the term `l = 0` is `0`, since `0 ^ (-s) = 0` in Lean. For `k = 1` this is the expansion
`∑ (|l|² / A)^(-s) = π / (s - 1) + π (2 γ - log (A |Δ|^(1/6) / π²)) + o(1)` as `s` decreases to
`1`. -/
lemma New.kronecker_limit (L : PeriodPair) (k : ℝ) (hk : 0 < k) :
    ∃ F : ℝ → ℝ,
      -- (a) the value at 1
      F 1 = π * k ∧
      -- (b) the right derivative at 1
      HasDerivWithinAt F
        (F 1 *
          (2 * eulerMascheroniConstant - Real.log (PeriodPair.area L / k / π ^ 2) -
            Real.log ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ / 6))
        (Ioi 1) 1 ∧
      -- (c) the series for 1 < s < 2
      ∀ s ∈ Ioo 1 2,
        HasSum (fun l : L.lattice ↦ (s - 1) * (‖l.val‖ ^ 2 / k / L.area) ^ (-s)) (F s) := by
  -- Write the lattice as `a (ℤ τ + ℤ)`, `τ = x + i y`. The sum `∑ |m τ + n|^(-2s)` is
  -- `T s + G s / (s - 1)`, with `T` right-continuous and `G` differentiable at `s = 1`. The value
  -- `T 1` involves `log |∏ (1 - q ^ n)|`, and so does the logarithm of the discriminant.
  obtain ⟨a, ⟨⟨x, y⟩, hy : 0 < y⟩, e, hL, ha, h_area⟩ := exists_lattice_eq_mul_tau L
  let T : ℝ → ℝ := regularPart x y
  let G : ℝ → ℝ := betaFactor y
  have hG_one : G 1 = π / y := betaFactor_one y
  refine ⟨fun s ↦ ((s - 1) * T s + G s) * (k * y) ^ s, ?_, ?_, fun s hs ↦ e.hasSum_iff.1 ?_⟩
  · simp [hG_one, field]
  · have hG : HasDerivAt G (-2 * π / y * (Real.log 2 + Real.log y)) 1 := hasDerivAt_betaFactor hy
    -- The slope of `(s - 1) * T s` at `1` is `T s`, so continuity of `T` gives the derivative.
    have hT_deriv : HasDerivWithinAt (fun s : ℝ ↦ (s - 1) * T s) (T 1) (Ioi 1) 1 := by
      rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
      refine tendsto_nhdsWithin_congr (fun s hs ↦ ?_) (continuousWithinAt_regularPart hy)
      simp [T, slope_def_field, sub_ne_zero.2 (mem_Ioi.1 hs).ne']
    have h_pow : HasDerivWithinAt (fun s : ℝ ↦ (k * y) ^ s)
        (Real.log (k * y) * 1 * (k * y) ^ (1 : ℝ)) (Ioi 1) 1 :=
      (hasDerivWithinAt_id 1 (Ioi 1)).const_rpow (mul_pos hk hy)
    let P : ℂ := ∏' j : ℕ, (1 - eta_q j ⟨x, y⟩)
    have hP : P ≠ 0 := eta_tprod_ne_zero hy
    have hT_one : T 1 = 2 * (-2 * π / y * Real.log ‖P‖ + π ^ 2 / 6 +
        π / y * eulerMascheroniConstant) := regularPart_one hy
    -- `g₂³ - 27 g₃² = (2 π / a)^12 * q * ∏ (1 - q^(j+1))^24` and `|q| = exp (-2 π y)`.
    have h_disc : Real.log ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ =
        12 * (Real.log 2 + Real.log π - Real.log ‖a‖) - 2 * π * y + 24 * Real.log ‖P‖ := by
      rw [g₂_pow_three_sub_g₃_sq_eq_discriminant hL]
      norm_num [discriminant, ModularForm.eta, P, hP, norm_exp, qParam, Real.log_mul, log_div, ha]
      ring
    have h_log_area : Real.log (L.area / k / π ^ 2) =
        2 * Real.log ‖a‖ + Real.log y - Real.log k - 2 * Real.log π := by
      simp [h_area, Real.log_mul, log_div, ha, hy.ne', hk.ne']
    have h_deriv : HasDerivWithinAt (fun s : ℝ ↦ ((s - 1) * T s + G s) * (k * y) ^ s)
        ((T 1 + -2 * π / y * (Real.log 2 + Real.log y)) * (k * y) ^ (1 : ℝ) +
          ((1 - 1) * T 1 + G 1) * (Real.log (k * y) * 1 * (k * y) ^ (1 : ℝ))) (Ioi 1) 1 :=
      (hT_deriv.add hG.hasDerivWithinAt).mul h_pow
    refine h_deriv.congr_deriv ?_
    beta_reduce
    rw [hT_one, hG_one, h_disc, h_log_area, Real.log_mul hk.ne' hy.ne', rpow_one]
    field
  · let f (p : ℤ × ℤ) : ℝ := ‖p.1 * (⟨x, y⟩ : ℂ) + p.2‖ ^ (-2 * s)
    have hf : Summable f := summable_norm_mul_add_rpow hy (by linarith [hs.1])
    have h_total : (s - 1) * ∑' p : ℤ × ℤ, f p = (s - 1) * T s + G s :=
      sub_one_mul_tsum_norm_mul_add_rpow hy hs
    have h_sum : HasSum (fun p : ℤ × ℤ ↦ (s - 1) * f p * (k * y) ^ s)
        (((s - 1) * T s + G s) * (k * y) ^ s) := by
      simpa [h_total] using (hf.hasSum.mul_left (s - 1)).mul_right ((k * y) ^ s)
    -- The factor `‖a‖ ^ 2` cancels between `‖l‖ ^ 2` and the area, leaving `(k * y) ^ s`.
    refine h_sum.congr_fun fun p ↦ ?_
    simp [f, hL, h_area, hk, hy, mul_pow, div_rpow, mul_rpow, rpow_neg, rpow_mul, le_of_lt, field]
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.SchurMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Schur matrices, the standard basis of ∇, its weights and the highest vector

Polynomials are taken in the entries of an array y with rows (τ, a). Here κ_τ(h) is the number of
columns of height h at the place τ; `New.rankAt n τ` = |n_τ|, and
λ = `New.diagramWeight (rankAt n) κ` has λ(τ, k) = Σ_{k<h<|n_τ|} κ_τ(h). The products
b_i = `New.nablaBasis` of minors of y along standard fillings form a basis of the module
∇ = `New.nablaFamily` of Borel semi-invariants. The Schur matrix S_κ(z) = `New.schur κ z` of a
family of matrices z_τ records the expansion of b'_i(zy); for square z this gives a polynomial
representation of ∏_τ GL(n_τ), which `New.weylRep` twists by integer powers of determinants. For one
place and a one-row shape, S_κ over ℂ is a symmetric power, and, over a topological ring, S_κ(z) is
continuous in z for square z.

## Main definitions and results

* `New.linearIndependent_nablaBasis`, `New.range_nablaCombination`: the b_i form a basis of ∇ over
  every commutative ring.
* `New.sum_schur_smul_nablaBasis`, `New.GL.schur_eq_of_expansion`: row i of S_κ(z) is characterised
  by the expansion of b'_i(zy) in the products b_j(y) ∏_τ det(y_τ)^{d_τ}, with
  d = `New.schurDetExp`.
* `New.schur_map`, `New.schur_mul_left`, `New.schur_mul_right`, `New.schur_apply_eq_prod`: base
  change, multiplicativity, and the product over the places τ.
* `New.schur_diagonal`, `New.weyl_character`: diagonal matrices and Weyl's character formula.
* `New.weylRep κ e` is the matrix representation of `∏ τ, GL (n τ) R` of weight `(κ, e)`: the Schur
  matrix `New.schur κ g` twisted by the powers `det (g τ) ^ e τ`, with integer exponents `e τ`.
* `New.map_nablaBasis_eq_map_weylKernel_mul_weylEval`: fix enumerations e_τ of the rows. Let φ be a
  linear form with φ(b_i) ≠ 0 only if λ(τ, e_τ(a)) ≤ `New.tableauWeight` i τ a for every row (τ, a).
  Then φ(b_i) = φ(k)·b_i(y). Here y is the permutation array of e (`New.permArray`), and k is the
  kernel `New.weylKernel` at y, a substitution (`New.rowSubst`) of the product `New.highestPoly` of
  leading minors, with value k(y) = 1. So on the span of the b_i, φ is determined by its value on k.

Notions from other files:
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.rowSubst`: For matrices z_τ of size n'_τ×n_τ, the algebra homomorphism f ↦ f(zy) sending
  variable y_{(τ,b),i} to Σ_a z_τ(b,a) y_{(τ,a),i}.
* `New.WeylIndexFamily`: The type of families choosing, for each place τ, a filling in the chosen
  standard set with rows n_τ, heights below |n_τ| and multiplicities κ_τ.
* `New.schurDetExp`: The natural number κ_τ(|n_τ|) if |n_τ| < |n'_τ|, and 0 otherwise, as a function
  of the place τ.
* `New.FitsRanks`: For row families n and n', the condition, at every place τ, that |n_τ| ≤ |n'_τ|
  and κ_τ(h) = 0 for |n_τ| < h < |n'_τ|.
* `New.detPow`: The product over places τ of the determinant of the variables in all rows of block τ
  (fixed enumeration) and first |n_τ| columns, raised to e_τ.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.MinorBasis` for sources.
-/

/-!
## The standard basis of ∇ and Schur matrices

Rectangular z_τ, of size n'_τ × n_τ, are allowed under the condition `New.FitsRanks`.
-/

/-! ## Schur representations twisted by determinants -/

/-!
## Weights of the basis, evaluation vectors, the highest basis vector, one-row shapes

Weights of the standard basis b_i = `New.nablaBasis` of the module ∇ = `New.nablaFamily`.

* `New.sum_tableauWeight_le`: the weight of each b_i is dominated by the partition
  λ = `New.diagramWeight`.
* `New.schur_mulVec_weylEval`: the Schur matrix of z carries the vector of values b_j(y)
  (`New.weylEval`) to the vector of values at zy, up to a power of determinants of y.
* `New.map_nablaBasis_eq_map_weylKernel_mul_weylEval`: a linear form that sees only basis vectors of
  highest weight is determined by its value on the kernel `New.weylKernel`.
-/

namespace New

variable {Φ : Type}
  {R : Type} [CommRing R] [Fintype Φ]
  {n : Φ → Type} {n' : Φ → Type _}
  {κ : Φ → ℕ → ℕ} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)]

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.«GL» _root_.Equiv _root_.Fintype

/-- One place (Φ = Unit) with a row type m of size |m| > 1, and column multiplicities k with
k(1) = a and k(h) = 0 for 1 < h < |m|: the shape is one row of length a. `New.WeylIndexFamily`
indexes the basis `nablaBasis` b, and S_k(z) (`New.schur`) is the matrix whose row i holds chosen
coordinates of b_i(z y) in the family b_j(y)·det(y)^d. Let q : σ ≃ m be a bijection. Then there is a
bijection φ from these basis indices to the exponents of degree a in σ (`New.Monomials`) such that,
for all complex c and square z, c^a·S_k(z)_{ij} is the (φ j, φ i) entry of the a-th symmetric power
`New.symPowMatrix` of c·zᵀ reindexed along q. -/
lemma exists_equiv_schur_one_row_eq_symPowMatrix {a : ℕ} {m σ : Type} [Fintype m] [DecidableEq m]
    [Fintype σ] [DecidableEq σ] {k : ℕ → ℕ} (q : σ ≃ m) (h_card : 1 < Fintype.card m)
    (h_k_eq : ∀ i : ℕ, i > 0 → i < Fintype.card m → k i = if i = 1 then a else 0) :
    ∃ φ : WeylIndexFamily (fun _ : Unit ↦ m) (fun () ↦ k) ≃ Monomials σ a,
      ∀ (c : ℂ) (z : Matrix m m ℂ) (i j : WeylIndexFamily (fun _ : Unit ↦ m) fun _ : Unit ↦ k),
        c ^ a * schur (fun () ↦ k) (fun _ ↦ z) i j =
          symPowMatrix a (c • zᵀ.submatrix q q) (φ j) (φ i) := by
  -- Only columns of height `1` count, so each basis vector is a monomial of degree `a` in the
  -- first column of variables, and all such monomials occur. In this basis `schur` is the matrix
  -- of a linear substitution on forms of degree `a`.
  have h_size : ∑ h ∈ range (card m), h * k h = a := by grind [sum_eq_ite 1]
  have h_monomial (i : WeylIndexFamily (fun _ : Unit ↦ m) fun () ↦ k) :
      ∃ d : Monomials σ a,
        nablaBasis ℂ (fun _ ↦ m) (fun () ↦ k) i =
          bind₁ (fun b ↦ X (⟨(), q b⟩, 0)) (monomial d 1) := by
    -- The exponent of `b` is the number of entries of the filling equal to `q b`.
    refine ⟨⟨∑ h, ∑ j, ∑ s, Finsupp.single (q.symm ((i ()).val h j s)) 1, ?_⟩, ?_⟩
    · -- its degree is the number of boxes, `a`
      simp [sum_comm (γ := σ), ← h_size, sum_range, mul_comm]
    -- Unfolded, the left side is the product of the minors of the columns, the right side the
    -- product of the variables `X (entry, 0)` over all entries.
    simp [nablaBasis, monomial_sum_one, ← X.eq_1, tableauPoly, minor]
    -- Compare column by column, by the height of the column: minors of size `0` and `1` are the
    -- products of their variables, and there are no columns of height at least `2`.
    congr! with ⟨_ | _ | _⟩
    · -- height `0`: the empty determinant and the empty product
      simp [univ_eq_empty]
    · -- height `1`: a `1 × 1` determinant
      simp
    · -- height at least `2`: `k h = 0` by `h_k_eq`
      grind [cases Fin]
  choose φ hφ using h_monomial
  -- Distinct basis vectors are distinct monomials.
  have h_inj : Function.Injective φ := fun i j h_eq ↦
    (linearIndependent_nablaBasis (R := ℂ)).injective (by rw [hφ, hφ, h_eq])
  have h_surj : Function.Surjective φ := by
    rintro ⟨d, hd⟩
    -- A monomial of degree `a` in the first column is semi-invariant of the right weight.
    have h_mem : bind₁ (fun b ↦ X (⟨(), q b⟩, 0)) (monomial d 1) ∈
        nablaFamily ℂ (fun _ ↦ m) fun () ↦ k := by
      -- Only columns of height `1` count, `k 1 = a` of them: the weight is `a` at `((), 0)`.
      simp_all [mem_nabla, monomial_eq, borelMul, mul_pow, prod_pow_eq_pow_sum, prod_mul_distrib,
        diagramWeight]
      rw [sum_eq_ite 1]
      · simp [h_card, h_k_eq 1 one_pos h_card, mul_comm]
      · intro h h_mem_range h_ne_one
        rcases Nat.eq_zero_or_pos h with h_zero | h_pos
        · simp [h_zero]
        · simp [h_k_eq h h_pos (mem_range.mp h_mem_range), h_ne_one]
    -- so it is a combination `Σ_i c_i b_i` of the basis vectors, which are the monomials `φ i`.
    by_contra h_miss
    obtain ⟨c, h_sum⟩ : ∃ c : (WeylIndexFamily (fun _ : Unit ↦ m) fun () ↦ k) → ℂ,
        ∑ i, c i • nablaBasis ℂ (fun _ ↦ m) (fun () ↦ k) i =
          bind₁ (fun b ↦ X (⟨(), q b⟩, 0)) (monomial d 1) :=
      ⟨_, sum_coords_nablaBasis h_mem⟩
    -- Rename the variable `(q b, 0)` back to `b` and take the coefficient of `d`: it is `0` on the
    -- left, where no `φ i` is `d`, and `1` on the right.
    have h_coeff :
        (rename (fun x : ((_ : Unit) × m) × ℕ ↦ q.symm x.1.snd)
          (∑ i, c i • nablaBasis ℂ (fun _ ↦ m) (fun () ↦ k) i)).coeff d =
        (rename (fun x : ((_ : Unit) × m) × ℕ ↦ q.symm x.1.snd)
          (bind₁ (fun b ↦ X (⟨(), q b⟩, 0)) (monomial d 1))).coeff d := by
      rw [h_sum]
    have h_ne : ∀ i, (φ i : σ →₀ ℕ) ≠ d := fun i h_eq ↦ h_miss ⟨i, Subtype.ext h_eq⟩
    -- With the coefficients computed, `h_coeff` reads `0 = 1`.
    simp [hφ, rename_bind₁, h_ne, MvPolynomial.coeff_sum] at h_coeff
  have h_bij : Function.Bijective φ := ⟨h_inj, h_surj⟩
  refine ⟨.ofBijective φ h_bij, ?_⟩
  intro c z i j
  -- The scalar `c` comes out of the Schur matrix as `c ^ a` (`schur_smul`).
  have h_scalar : c ^ a * schur (fun () ↦ k) (fun _ ↦ z) i j =
      schur (fun () ↦ k) (fun () ↦ c • z) i j := by simp [schur_smul, h_size]
  rw [h_scalar]
  -- By `schur_eq_of_expansion`, the Schur matrix is the matrix that expands the substituted basis.
  apply congrFun₂ (schur_eq_of_expansion fun i ↦ ?_)
  let f : MvPolynomial σ ℂ := linSubst (c • zᵀ.submatrix q q) (monomial (φ i).1 1)
  have h_expand : ∑ β : Monomials σ a, f.coeff β • monomial β 1 = f :=
    sum_monomials_eq_of_isHomogeneous ((φ i).isHomogeneous_linSubst _)
  -- Substitute the first column of variables into this expansion of `f`.
  have h_subst : bind₁ (fun b ↦ X ((⟨(), q b⟩ : Σ _ : Unit, m), 0))
        (∑ β : Monomials σ a, f.coeff β • monomial β 1) =
      bind₁ (fun b ↦ X ((⟨(), q b⟩ : Σ _ : Unit, m), 0)) f := by rw [h_expand]
  -- Reindex the sum over monomials by the bijection `φ`.
  rw [← h_bij.sum_comp (fun β : Monomials σ a ↦ f.coeff β • monomial (β : σ →₀ ℕ) 1)] at h_subst
  simpa [f, hφ, monomial_eq, reindex_equiv q, symPowMatrix, linSubst, rowSubst] using h_subst

end New

/-! ## Continuity of Schur matrices -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.IntegralPowerSeries
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDiscreteTopologyDiscreteUnits _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral power series over ℂ_p: jets, the chain rule and the exponential

A power series over `ℂ_[p]` is called integral if it comes, through `New.seriesToCp`, from a series
with coefficients in the ring of integers of `ℂ_[p]`.

## Main definitions and results

* `New.mem_range_seriesToCp`: a series in one variable is integral iff all its coefficients have
  norm at most one.
* `New.pderiv_subst`: the chain rule for partial derivatives of a substitution of power series.
* `New.jet_subst_linearSeries`: for a linear substitution `M`, the jet `P(∂) (F ∘ M) (0)` is the jet
  of `F` along the polynomial `New.linSubst M P` obtained from `P` by the transposed substitution.
* `New.expSubst`: the exponential `exp a` of a power series `a` in several variables without
  constant term; it turns finite sums into products (`New.expSubst_add`, `New.expSubst_sum`).
* `New.padicValNat_factorial_mem_Icc`: `n / (p - 1) - v_p(n!)` lies in `[0, K]` for `n < p ^ K`.
* `New.rpow_le_norm_factorial`: the lower bound `p ^ (-n / (p - 1)) ≤ ‖n!‖` for the `p`-adic norm.

Notions from other files:
* `New.jet`: the bilinear pairing `P(∂)F(0)` of a polynomial `P` with a power series `F`, the sum
  over exponents `d` of `d!` times the product of the `d`-th coefficients of `P` and `F`.
* `New.linearSeries`: the linear form `∑ c_i z_i`, as a power series in the variables `z_i`.
* `New.linSubst`: for a matrix `M` over `R`, the `R`-algebra map of polynomial rings that sends
  `X_b` to `∑_t M_(t b) X_t`.

## Relation to the literature

Known results: the chain rule and the functional equation of the exponential for formal power
series, and Legendre's formula for the valuation of a factorial.
-/

/-! ## The inclusion of integral power series -/

section PadicSeriesDefs

variable {p : ℕ} [Fact p.Prime] {σ : Type}

/-- The inclusion of power series over the integers `valRingCp p` into power series over `ℂ_[p]`, as
a ring homomorphism. -/
noncomputable abbrev New.seriesToCp : MvPowerSeries σ (valRingCp p) →+* MvPowerSeries σ ℂ_[p] :=
  MvPowerSeries.map (σ := σ) (valRingCp p).subtype

@[simp]
lemma New.seriesToCp_smul (k : valRingCp p) (f : MvPowerSeries σ (valRingCp p)) :
    seriesToCp (p := p) (σ := σ) (k • f) = (k : ℂ_[p]) • seriesToCp f :=
  rfl

end PadicSeriesDefs

/-! ## Integral series, units, partial derivatives and linear forms -/

section IntegralSeries

open _root_.MvPowerSeries _root_.GRHReadable.PowerSeries _root_.PowerSeries

namespace New

variable {σ : Type*} {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]

/-- A power series `f` in one variable over `ℂ_[p]` comes from a series over the ring of integers
`valRingCp p` if and only if all its coefficients have norm at most one. -/
lemma mem_range_seriesToCp {f : ℂ_[p]⟦X⟧} :
    f ∈ seriesToCp.range ↔ ∀ n : ℕ, ‖f.coeff n‖ ≤ 1 := by
  constructor
  · rintro ⟨g, rfl⟩ n
    exact (g.coeff (Finsupp.single () n)).property
  · intro hf
    have h_mem (d : Unit →₀ ℕ) : f d ∈ valRingCp p := by
      rw [d.unique_single]
      exact hf (d ())
    exact ⟨fun d ↦ ⟨f d, h_mem d⟩, rfl⟩

lemma map_pderiv (Ψ : R →+* S) (i : σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.map Ψ (pderiv R i f) = pderiv S i (MvPowerSeries.map Ψ f) := by
  ext
  simp [coeff_pderiv]

@[simp]
lemma isUnit_integer_iff_norm_eq_one {c : valRingCp p} : IsUnit c ↔ ‖(c : ℂ_[p])‖ = 1 :=
  Valued.integer.isUnit_iff_norm_eq_one

@[simp]
lemma constantCoeff_linearSeries [Fintype σ] (c : σ → R) :
    MvPowerSeries.constantCoeff (linearSeries c) = 0 := by
  simp [linearSeries]

end New

end IntegralSeries

/-! ## The chain rule and jets of linear substitutions -/

section JetChainRule

open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.MvPowerSeries.WithPiTopology


/-- Partial derivatives of power series are continuous for the coefficientwise topology. -/
lemma New.continuous_pderiv_of_continuousMul {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [ContinuousMul R] (i : σ) : Continuous (pderiv R i) := by
  refine continuous_pi fun d ↦ ?_
  change Continuous fun F : MvPowerSeries σ R ↦ coeff d (pderiv R i F)
  simp only [coeff_pderiv]
  exact (continuous_coeff R _).mul continuous_const

variable {ι : Type _} {κ : Type _} {R : Type _} [CommRing R] [Fintype ι] in
/-- The chain rule for power series: if the family `a` can be substituted into series in the
variables `ι`, then `∂_k F(a) = ∑_i (∂_i F)(a) * ∂_k a_i`. -/
@[simp]
lemma New.pderiv_subst {a : ι → MvPowerSeries κ R} (ha : HasSubst a) (k : κ)
    (F : MvPowerSeries ι R) :
    pderiv R k (subst a F) = ∑ i : ι, (pderiv R i F).subst a * pderiv R k (a i) := by
  classical
  -- With the discrete topology on `R` both sides are continuous in `F` and polynomials are dense,
  -- so it suffices to prove the chain rule for polynomials.
  let : UniformSpace R := ⊥
  have h_cont : Continuous (subst (R := R) a) := continuous_subst ha
  refine denseRange_toMvPowerSeries.induction_on F ?_ fun Q ↦ ?_
  · have h_pderiv (i : ι) : Continuous (pderiv R i) := continuous_pderiv_of_continuousMul i
    exact isClosed_eq ((continuous_pderiv_of_continuousMul k).comp h_cont) (by fun_prop)
  · simp only [subst_coe, pderiv_coe]
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add P Q hP hQ => simp [hP, hQ, add_mul, sum_add_distrib]
    | mul_X P i hP =>
      -- the Leibniz rule on both sides
      simp [hP, add_mul, sum_add_distrib, mul_sum, apply_ite, mul_assoc, Pi.single_apply]

/-- Jets of a linear substitution. Let `M` be a matrix and substitute the linear forms
`(M z)_i = ∑_k M_(i k) z_k` into the series `F`. The jet `P(∂) F(M z) (0)` equals the jet of `F`
along `linSubst M P`, the polynomial `P(Mᵀ x)`. -/
lemma New.jet_subst_linearSeries {ι κ R : Type} [CommRing R] [Fintype ι] [Fintype κ]
    (M : Matrix ι κ R) (P : MvPolynomial κ R) :
    ∀ F : MvPowerSeries ι R,
      jet R P (subst (fun i : ι ↦ linearSeries (M i)) F) = jet R (linSubst M P) F := by
  classical
  have hM : HasSubst fun i : ι ↦ linearSeries (M i) :=
    hasSubst_of_constantCoeff_zero fun i ↦ constantCoeff_linearSeries (M i)
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro F
    have h_const : constantCoeff (subst (fun i : ι ↦ linearSeries (M i)) F) = constantCoeff F := by
      rw [constantCoeff_subst hM, finsum_eq_single _ 0 fun d hd ↦ ?_]
      · simp
      obtain ⟨i, hi⟩ : ∃ i : ι, d i ≠ 0 := Finsupp.ne_iff.1 hd
      simp [Finsupp.prod_fintype, prod_eq_zero (mem_univ i), hi]
    simp [jet_eq_sum, h_const]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P k hP =>
    intro F
    -- A factor `X k` acts on the series as `∂_k`, and the chain rule moves the derivative inside.
    have h_chain : pderiv R k (subst (fun i : ι ↦ linearSeries (M i)) F) =
        ∑ i : ι, M i k • subst (fun i : ι ↦ linearSeries (M i)) (pderiv R i F) := by
      rw [pderiv_subst hM]
      simp [linearSeries, pderiv_X, Pi.single_apply]
    have h_lin : linSubst M (P * .X k) = ∑ i : ι, M i k • (linSubst M P * .X i) := by
      simp [linSubst, mul_sum]
    simp only [h_lin, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, jet_mul_X,
      h_chain, hP]

end JetChainRule

/-! ## The exponential of a series and p-adic norms of factorials -/

section PadicExp

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.Nat _root_.Nat _root_.List

namespace New

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

/-- The series `exp a`, obtained by substituting `a` into the exponential series over `ℂ_[p]`. It is
meaningful when `a` has no constant term. -/
noncomputable abbrev expSubst (a : MvPowerSeries σ ℂ_[p]) : MvPowerSeries σ ℂ_[p] :=
  (exp ℂ_[p]).subst a

/-- Substituting a series `a` without constant term into `f` keeps the constant term of `f`. -/
@[simp]
lemma constantCoeff_subst_of_constantCoeff_eq_zero (a : MvPowerSeries σ ℂ_[p])
    (ha : a.constantCoeff = 0) (f : ℂ_[p]⟦X⟧) :
    (subst a f).constantCoeff = constantCoeff f := by
  rw [constantCoeff_subst (.of_constantCoeff_zero ha),
    finsum_eq_single _ 0 fun d hd ↦ by simp [ha, hd]]
  simp

/-- The functional equation `exp (a + b) = exp a * exp b` for series `a`, `b` without constant
term. -/
lemma expSubst_add (a : MvPowerSeries σ ℂ_[p]) {b : MvPowerSeries σ ℂ_[p]}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    expSubst (a + b) = expSubst a * expSubst b := by
  -- The universal case in two variables: `exp (X 0 + X 1) = exp (X 0) * exp (X 1)`.
  have h_univ : expSubst (.X 0 + .X 1 : MvPowerSeries (Fin 2) ℂ_[p]) =
      expSubst (.X 0) * expSubst (.X 1) := by
    ext e
    -- The coefficients agree: `(m + n).choose m / (m + n)! = 1 / m! * (1 / n!)`.
    rw [coeff_subst_X_zero_add_X_one, coeff_subst_X_zero_subst_mul_X_one]
    simp [cast_add_choose]
    field [factorial_ne_zero]
  -- Substituting `a` for `X 0` and `b` for `X 1` commutes with the exponential.
  have hab : MvPowerSeries.HasSubst ![a, b] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp [ha, hb])
  have h_comm (F : MvPowerSeries (Fin 2) ℂ_[p]) (hF : F.constantCoeff = 0) :
      (expSubst F).subst ![a, b] = expSubst (F.subst ![a, b]) :=
    -- `PowerSeries.subst` is `MvPowerSeries.subst` for a family indexed by `Unit`
    MvPowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hF).const hab _
  simpa [MvPowerSeries.subst_add hab, MvPowerSeries.subst_mul hab, h_comm,
    MvPowerSeries.subst_X hab] using congrArg (MvPowerSeries.subst ![a, b]) h_univ

/-- The exponential of a finite sum of series without constant term is the product of their
exponentials. -/
lemma expSubst_sum {I : Type*} {t : Finset I} {a : I → MvPowerSeries σ ℂ_[p]}
    (h_const : ∀ i : I, (a i).constantCoeff = 0) :
    expSubst (t.sum a) = ∏ i ∈ t, expSubst (a i) := by
  induction t using Finset.cons_induction with
  | empty => simp [subst_zero_eq_C_constantCoeff]
  | cons i t hi ih => simp [expSubst_add _ (h_const i), h_const, ih]

/-- The norm of a nonzero natural number `n` in `ℂ_[p]` is `p ^ (-v_p(n))`. -/
lemma norm_natCast_eq_inv_pow_padicValNat {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℂ_[p])‖ = (p : ℝ)⁻¹ ^ padicValNat p n := by
  simpa [Padic.norm_eq_zpow_neg_valuation, hn] using PadicComplex.norm_extends' p n

/-- Substituting `a` into the rescaled series `f(c X)` is substituting `c • a` into `f`. -/
@[simp]
lemma subst_rescale_eq_subst_smul {c : ℂ_[p]} (a : MvPowerSeries σ ℂ_[p]) (ha : HasSubst a)
    (f : ℂ_[p]⟦X⟧) :
    (rescale c f).subst a = f.subst (c • a) := by
  rw [rescale_eq_subst, subst_comp_subst_apply (.smul_X' c) ha, subst_smul ha, subst_X ha]

end New

end PadicExp

/-! ## Renaming the variables of a jet -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.HermiteForm
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hermite forms over valuation pairs and integral matrices over valued fields

We reduce the columns and rows of matrices over a ring `A` by invertible matrices over a subring
`R`, under the hypothesis `New.IsValuationPair`. It says that any two elements `a, b` of `A` are
`R`-multiples of `a - e * (a - b)` for some idempotent `e` of `R`. It holds for a valuation domain
`A` with `R = ⊤`. For a field with a valuation into `ℤᵐ⁰`, we bound the entries of matrix products
and give a determinant test for integral invertible matrices.

## Main definitions and results

* `New.IsValuationPair.hermite`: Hermite form `y = U_ι * D` with `U ∈ GL_n(R)`, `D` block
  triangular.
* `New.IsValuationPair.exists_isPrimitiveMatrix_mul`: a matrix with a left inverse becomes primitive
  (`New.IsPrimitiveMatrix`) after multiplication by an invertible block triangular matrix.
* `New.IsValuationPair.exists_mul_clear_cols`: the transposed form, clearing the columns outside
  the image of `ι`.
* `New.mem_intGL_iff_det`: `g` lies in `New.intGL n 𝒪[F]` (the image of `GL n 𝒪[F]` in `GL n F`) iff
  its entries are integral and `v (det g) = 1`.

Notions from other files:
* `New.intGL n R`: the subgroup `GL_n(R)` of `GL_n(A)` of matrices that have their entries and
  those of their inverse in the subring `R`.
* `New.transvectionGL`: for distinct indices `i, j` and `a` in `A`, the element `1 + aE_{ij}` of
  `GL_n(A)`, with inverse `1 − aE_{ij}`.
* `New.IsPrimitiveMatrix R X`: `X` has entries in `R` and a left inverse with entries in `R`.

## Relation to the literature

The property `New.IsValuationPair` and the Smith normal form are in
`Lib.General.LinearAlgebra.IntegralLattices`.
-/

/-!
## Hermite forms over valuation pairs

`New.intGL` is `GL_n(R)` inside `GL_n(A)`; `wt` orders the columns, and an embedding `ι` picks the
pivot row of each column.
-/

section Hermite

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ValuationRing

namespace New

variable {A n k : Type*} [CommRing A] {R : Subring A} [Fintype n] [DecidableEq n]

/-- A valuation domain `A` with the subring `R = ⊤` is a valuation pair: any two elements `a`, `b`
are multiples of `a - e * (a - b)` for some idempotent `e`. -/
lemma isValuationPair_top [IsDomain A] [ValuationRing A] : IsValuationPair (⊤ : Subring A) := by
  intro a b
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := dvd_total a b
  · -- if `a ∣ b`, take `e = 0`: both elements are multiples of `a`
    exact ⟨0, by simp, by simp [Submodule.mem_span_singleton, Subring.smul_def, mul_comm a]⟩
  · -- if `b ∣ a`, take `e = 1`: both elements are multiples of `b`
    exact ⟨1, by simp, by simp [Submodule.mem_span_singleton, Subring.smul_def, mul_comm b]⟩

end New

end Hermite

/-!
## Integral invertible matrices

A fact on matrices over a field `F` with a valuation `v` into `ℤᵐ⁰`, written multiplicatively
(`v x ≤ 1` on the integers `𝒪[F]`): a determinant test for membership in `GL_n(𝒪[F])`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.SUnitsAndClassNumber
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

open _root_.NumberField in

/-- For every ideal `I` of the ring of integers of a number field, some power `I ^ n` with
`n ≠ 0` is principal. -/
lemma New.exists_ideal_pow_eq_span_singleton {F : Type*} [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) : ∃ n ≠ (0 : ℕ), ∃ y : 𝓞 F, I ^ n = Ideal.span {y} := by
  rcases eq_or_ne I 0 with rfl | hI
  · exact ⟨1, one_ne_zero, 0, by simp⟩
  -- the class of `I` has trivial `n`-th power, where `n` is the class number
  let J : nonZeroDivisors (Ideal (𝓞 F)) := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  have h_one : ClassGroup.mk0 (J ^ classNumber F) = 1 := by simp [classNumber]
  exact ⟨_, classNumber_ne_zero F, ((ClassGroup.mk0_eq_one_iff _).mp h_one).principal⟩

/-! ## Generators of ideal powers large at every complex embedding -/

/-!
## The ring of integers of an imaginary quadratic field in ℂ

The ring `New.quadInt d` (the integers of K = ℚ(√−d), inside ℂ) contains
ω = `New.quadGen d` = (1 + i√d)/2 and is stable under complex conjugation; ω + ω̄ = 1. For
membership in `quadInt d`, d is assumed to be a prime ≡ 7 mod 8 (`New.PrimeSevenModEight`).
-/

namespace New

lemma conj_quadGen {d : ℕ} : starRingEnd ℂ (quadGen d) = 1 - quadGen d := by
  simp [quadGen, map_ofNat]
  ring

variable {d : ℕ} [PrimeSevenModEight d]

/-- For a prime d ≡ 7 mod 8 (`PrimeSevenModEight d`), the image `quadInt d` in ℂ of the ring of
integers of ℚ(√−d) is stable under complex conjugation. -/
lemma conj_mem_quadInt {x : ℂ} (hx : x ∈ quadInt d) : starRingEnd ℂ x ∈ quadInt d := by
  obtain ⟨a, rfl⟩ := hx
  -- the embedding into ℂ takes `star` to complex conjugation
  exact ⟨star a, by aesop⟩

end New

/-! ## Dirichlet's S-unit theorem -/

/-! ## Nonzero algebraic integers are large at some infinite place -/

/-! ## A crude upper bound for the class number -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.HallAlgebra
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hall algebra of class functions: induction product, Mackey formula, Frobenius reciprocity

`New.Hall k` is the space of complex-valued functions on similarity classes of square matrices of
all sizes over a field `k`. For finite `k` it is a commutative ℂ-algebra in which the constant
function `New.Hall.constOne` is invertible. From here on `k` is finite. Let δ denote the block
average `New.Hall.blockAverage` over block triangular matrices. Then δ is multiplicative (Mackey's
formula) and adjoint to the induction product. This yields the adjoint `New.Hall.skew` of
multiplication, a derivation for cuspidal functions, and Frobenius reciprocity along parabolic
subgroups.

## Main definitions and results

* `New.Hall k`: complex-valued functions on `New.SimClass k`. The product is
  `(f * h) g = ∑ W, f (g | W) * h (g | V / W)` over stable `W` (a `finsum`), and `1` is the
  indicator of size `0`. The constant function with value `1` is `New.Hall.constOne`.
* `New.Hall.blockAverage`, `New.Hall.IsCuspidal`: the average over block triangular maps;
  cuspidality.
* `New.Hall.blockAverage_mul`: Mackey's formula, `δ(F * H) = δF * δH`, by a bijection between the
  stable subspaces of the block maps and triples (pair of stable subspaces, map, shear).
* `New.Hall.rankInner_mul_eq_rankInner_skew`: for `f` supported in dimension `d`,
  `New.Hall.skew d f` is adjoint to multiplication by `f`.
* `New.Hall.skew_mul`: for cuspidal `c` and `d ≠ 0`, `New.Hall.skew d c` is a derivation. It follows
  from Mackey's formula `New.Hall.blockAverage_mul` and the degree-zero case
  `New.Hall.rankInner_mul_of_isCuspidal`.
* `New.classInner_evalGL_prod`: the inner product `New.classInner` of a product with a class
  function `Y` is a mean over the group `New.parabolic b` of matrices that are block upper
  triangular for the levels `b : n → ι`; `New.blockHom b a` is the diagonal block of level `a`.

Notions from other files:
* `New.finMean`: the average of a complex function `f` on a finite set `G`: the sum of its values
  divided by the cardinality of `G`.
* `New.classInner f h`: the average over a finite group of `conj (f g) * h g`.

## Relation to the literature

Known; see `Lib.LocalGL.Green.TauFunctions` and `Lib.LocalGL.Green.CuspidalFunctions` for sources.
-/

noncomputable section

namespace New

/-!
## Similarity classes of matrices and the induction product

* `New.SimClass k`: similarity classes of square matrices of any size, invertible or not.
  `New.simClassOf g` is the class of an endomorphism `g`, and `New.SimClass.dim` and
  `New.SimClass.charpoly` give its size and characteristic polynomial. The size does not depend on
  the representative (`New.SimClass.dim_mk`).
-/

section HallDefs

open _root_.Module _root_.Quot

variable (k : Type*) [Field k]

variable {k}
  {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] (g : End k V) (c : SimClass k)

/-! ### The class of an endomorphism; stable subspaces -/

variable {g} (W : StableSubspace g) (n : ℕ) (F : Hall k)

/-! ### Particular class functions -/

/-- For a complex function F on similarity classes and an invertible matrix g in `GL n k`, indexed
by a finite type n, the value of F at the class of the endomorphism of `n → k` given by g. -/
def Hall.evalGL {n : Type*} [Fintype n] [DecidableEq n] (g : GL n k) :
    ℂ := F (simClassOf g.val.toLin')

end HallDefs

/-!
## The commutative ring of class functions and invertibility of the constant function

* `New.simClassOf_eq_dualMap`: an endomorphism is similar to its transpose; this gives
  commutativity.
-/

end New

/-!
## Frobenius reciprocity along parabolic subgroups

The proof removes the largest level and uses the adjunction
`New.Hall.rankInner_mul_eq_rankInner_skew`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Shintani.CosetRootChoice
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Root choices in a coset, induction, and extension of invariant characters

This file treats descent of class functions along a coset, as in Shintani descent. Given
`π : E →* Γ`, `σ ∈ Γ` and `j : G → E`, it defines root choices over `σ`. It defines the induction
`New.induceClassFn` of class functions and proves Frobenius reciprocity for it. It proves that
descent keeps inner products and commutes with induction. It also proves the following for a
`Γ`-invariant irreducible character `Y` of `G` and a virtual character `Φ` of `G ⋊ Γ` with
|Γ|⟨Φ,Φ⟩ = ⟨Φ|G,Φ|G⟩+|Γ|−1 and ⟨Y,Φ|G⟩ = 1+|Γ|m for some m ∈ ℤ. Under these conditions, the
function equal to `Y` on `G` and to `Φ` off `G` is an irreducible character of `G ⋊ Γ`
(`New.IsIrreducibleChar.extend_semidirect`). Here `New.classInner` is the mean of `conj f * h`,
and `New.virtualChars` is the span of the characters.

## Main definitions and results

* `New.DescendsOnCoset`: the function `h` on `E` descends to `f` on `G` over the coset of `σ`:
  `h s = f γ` for every `s : E` with `π s = σ` and every `γ : G` with `s ^ orderOf σ = j γ`.
* `New.IsRootChoice`, `New.exists_isRootChoice`: a conjugation-equivariant choice, for each `γ`, of
  a root `r γ` over `σ` with `r γ ^ orderOf σ = j γ`, and its existence for the units of an algebra
  over a finite field with a semilinear Galois action.
* `New.IsRootChoice.exists_conj_eq_of_map_eq`, `New.IsRootChoice.index_mul_finMean_eq_classInner`:
  the roots meet every class over `σ`, and descent keeps inner products.
* `New.IsRootChoice.descendsOnCoset_comp`: a function `g` invariant under the kernel of `π` descends
  to `g ∘ r`.
* `New.classInner_induceClassFn_of_surjective`: Frobenius reciprocity for `New.induceClassFn` when
  `π ∘ ρ` is onto.
* `New.DescendsOnCoset.induce`: descent commutes with induction.

Notions from other files:
* `New.IsIrreducibleChar`: `f` is an irreducible character, stated as three conditions: (a) `f` is a
  character, (b) `New.classInner f f = 1`, and (c) for every class function `h` and every `y`, `f 1
  * New.classInner f (h (· * y)) = New.classInner f h * f y`.

## Relation to the literature

Known; see `Lib.LocalGL.Shintani.LiftingGreenCharacters` and `Lib.LocalGL.Green.CuspidalFunctions`
for sources.
-/

namespace New

section CosetRoots

open _root_.GRHReadable.Finset _root_.Finset _root_.Function _root_.GRHReadable.Subgroup _root_.Subgroup _root_.ComplexConjugate _root_.SemidirectProduct _root_.AddMonoidAlgebra _root_.ZMod

attribute [local instance low] Fintype.ofFinite

variable {E E' Γ G G' : Type*} [Group E] [Group E'] [Group Γ] [Group G] [Group G'] [Finite E]
  [Finite E'] [Finite G] [Finite G'] (π : E →* Γ) (σ : Γ)

/-- The function `h` on `E` descends to `f` on `G` over the coset of `σ`: `h s = f γ` for every
`s : E` with `π s = σ` and every `γ : G` with `s ^ orderOf σ = j γ`. -/
def DescendsOnCoset (j : G → E) (h : E → ℂ) (f : G → ℂ) : Prop :=
  ∀ (s : E) (γ : G), π s = σ → s ^ orderOf σ = j γ → h s = f γ

/-- j is injective and r(γ) is a conjugation-equivariant (ord σ)-th root of j(γ) over σ, such
that any x ∈ ker π conjugating one r(δ) to an r(γ) lies in j(G). -/
@[local grind]
structure IsRootChoice (j : G →* E) (r : G → E) where
  /-- The homomorphism `j` is injective. -/
  injective : Injective j
  /-- `r γ` lies over `σ`. -/
  map_apply (γ : G) : π (r γ) = σ
  /-- The power of `r γ` by the order of `σ` is `j γ`. -/
  pow_orderOf (γ : G) : r γ ^ orderOf σ = j γ
  /-- The choice of roots is equivariant for conjugation by `G`. -/
  map_conj (v γ : G) : r (v * γ * v⁻¹) = j v * r γ * (j v)⁻¹
  /-- An element of the kernel of `π` that conjugates a chosen root to a chosen root lies in the
  image of `j`. -/
  mem_range_of_conj (x : E) (γ δ : G) : π x = 1 → x * r δ * x⁻¹ = r γ → x ∈ j.range

/-! ### Induction of class functions -/

/-! ### Semidirect products: existence of roots, extension of characters -/

end CosetRoots

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCategory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Divided power ideal, p-adic test rings, tilt, Witt vectors and reduction modulo p

This file sets up basic objects of the p-adic and crystalline comparison, for a prime p.
O_C = `New.OC` is the ring of integers of ℂ_p, O♭ = `New.Period.OFlat` is its tilt, and
ξ = `New.Period.xi` generates ker θ in A_inf = W(O♭). The prime p is implicit in `New.Period.OFlat`
and `New.Period.xi`. The file defines the ideal 𝔡(S) of the x with n! ∣ x^n for all n, and
categories of p-complete p-torsion-free test rings. Finally, it collects the commutative algebra of
flatness, reduction modulo an element and Witt vectors that is used throughout the p-adic
comparison.

## Main definitions and results

* `New.Variety.pdIdeal`: the ideal 𝔡(S) of the x with n! ∣ x^n for all n.
  `New.Variety.pdIdeal_le_comap`: ring maps send 𝔡(B) into 𝔡(k).
* `New.Variety.IsCompleteTorsionFree` and `New.Variety.CrysTest`: p-torsion-free p-complete rings,
  and the category of such S-algebras. `New.Variety.CrysTest.restrictScalars` restricts scalars.
* `New.Variety.baseChangeMap`, `New.Variety.HasFlatBaseChange`: the map M ⊗ H^n(N, Φ) → H^n(N,
  M ⊗ Φ), and the statement that it is bijective for flat M.
* `New.Variety.IsCell`, `New.Variety.PadicTest`: cells, and p-adic tests, which are non-empty
  products S of cells with a map from O_C = `New.OC`.
* `New.Variety.PadicTest.tilt`, `New.Variety.algCompletion`, `New.Variety.wittFunctor`,
  `New.Variety.periodAlg`: tilt, p-adic completion, Witt vectors, and the completion of T ⊗ W(b)
  over A_inf.

Notions from other files:
* `New.Variety.Comparison`: A comparison from F on C to F' on C': a functor φ: C' → C with a natural
  transformation β: F∘φ → F'.

## Relation to the literature

Known; see `Lib.PadicComparison.Crystalline.ComparisonMap`, `Lib.PadicComparison.Completion`,
`Lib.PadicComparison.Descent.AlmostDescent` and `Lib.PadicComparison.HodgeTate.PeriodMap` for
sources.
-/

noncomputable section

namespace New.Variety

/-!
## The divided power ideal and p-complete p-torsion-free test rings

No divided power structure is chosen.
-/

/-!
## The test category and coefficient functors

The test category and the coefficient functors of the p-adic comparison theorems. Cohomology
`New.Variety.H` N F n is an Ext group of functors C → Ab, and `New.Variety.moduleCoeff` makes a
functor to modules into coefficients.
-/

section PadicTests

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.AdicCompletion _root_.GRHReadable.New.Period _root_.WittVector _root_.ModuleCat _root_.GRHReadable.New.Variety.H

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S] (p : ℕ) [ThePrime p]
  (T M : Type) [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M] [Module T M]
  [IsScalarTower S T M] (m : M) (φ : C' ⥤ C) (N : AbFunctor C) (Φ : C ⥤ ModuleCat S)

/-! ### Tensor products of coefficients -/

variable {Φ}

variable (S) [Algebra Ainf T]

/-! ### Cells and p-adic tests -/

namespace PadicTest

end PadicTest

open _root_.GRHReadable.New.Variety.PadicTest _root_.Int

/-! ### Completion, Witt vectors and functors of points -/

variable {p S}

instance instIsCellOC : IsCell p OC := ⟨NeZero.out⟩

end PadicTests

/-!
## Flatness, reduction modulo an element and Witt vectors

* `New.Variety.pFlat`: the nonzero nonunit p♭ = ξ mod p of O♭. `New.Variety.IsPerfectTorsionFree` is
  the class of perfect, p♭-torsion-free O♭-algebras.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.WeilOperators
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Fock.isVacuum_realVac _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weil operators, orthogonal sums and transport of the reproducing model

This file defines the Weil operators of a multiplier action of a group `G` on `W` on the
reproducing model of a vacuum. It proves their cocycle relation, and shows that they preserve the
inner product. For cocycle `1` it defines the Weil representation and proves that it intertwines
the Heisenberg operators and is continuous. The file then treats orthogonal sums `W = W₁ × W₂`,
with tensor products of model vectors and Wiener's bound, and the transport of the model along
isomorphisms.

## Main definitions and results

* `New.Heisenberg.IsVacuum.weilOp_mul`, `New.Heisenberg.IsVacuum.modelInner_weilOp`: if c(g, 1) = 1,
  the Weil operators `New.Heisenberg.IsVacuum.weilOp` multiply up to the cocycle c and preserve the
  inner product.
* `New.Heisenberg.IsVacuum.weilRep`: for c = 1 the Weil representation; it intertwines ρ(x) and
  ρ(gx) (`New.Heisenberg.IsVacuum.weilRep_heisenbergOp`) and, for first countable G, is jointly
  continuous (`New.Heisenberg.IsVacuum.continuous_weilRep`). Elements that preserve `e` act by Δ(g)
  times substitution (`New.Heisenberg.IsVacuum.weilRep_apply_of_vacuum_smul`). The operator of g
  has norm at most ‖vac‖ |Δ(g)| (`New.Heisenberg.IsVacuum.norm_weilRep_le`).

Notions from other files:
* `New.Heisenberg.IsVacuum.Model`: the integrable functions v with v x = ∫ v y β(y, x) e(x - y),
  with the L¹ norm and the inner product `New.Heisenberg.IsVacuum.modelInner`.
* `New.Heisenberg.MultiplierAction`: an action of `G` on `W` preserving `β` and `μ`, with a
  multiplier `Δ` and a cocycle `c`.
* `New.Heisenberg.IsVacuum.heisenbergOp`, `New.Heisenberg.IsVacuum.vacElem`: the Heisenberg
  operators ρ(x) on the model and the vacuum `e` as an element of the model.

## Relation to the literature

This file contributes to the adelic Weil representation of a unitary group and the invariant theta
functional. See `Lib.Weil.MixedModel.ZeroTerm`. Sources: Weil; Kudla.

The usual proof of the product rule ω(g) ω(h) = ω(gh) compares ω with a Schrödinger model on a
Siegel parabolic subgroup of a split space, and then uses the Iwasawa decomposition and the sum
V ⊕ V⁻. The proof here does not use a Schrödinger model. The scalar c(g, h) in
ω(g) ω(h) = c(g, h) ω(gh) is an integral of three vacua times values of the multiplier
(`New.Heisenberg.IsVacuum.weilOp_inv_mul_weilOp_mul_weilOp`). Later files show directly that it is
1, from three local facts: a Gaussian determinant at the real places (`New.Fock.realAction`),
positivity at the split places and the sign of a Gauss sum at the inert places
(`New.stdLattice.mem_cocycleRadical`). The formulas of the Schrödinger model are then proved for the
slices in `Lib.Weil.MixedModel.ZeroTerm`.
-/

noncomputable section

/-!
## Weil operators: cocycle relation, unitarity and continuity

Below, `B` is an action of `G` on `W` with multiplier `Δ` and cocycle `c`
(`New.Heisenberg.MultiplierAction`), `A` one with cocycle `1`, `ρ = heisenbergOp` and
`vac = vacElem`.

* `New.Heisenberg.IsVacuum.weilOp`: the operator v ↦ Δ(g) ∫ v(y) ρ(gy) vac dμ(y).
* `New.Heisenberg.IsVacuum.integrated_moveBy_vacElem_eq_smul`: a nonzero overlap with the vacuum
  determines a unitary intertwining operator.
* `New.Heisenberg.IsVacuum.cocycleRadical`: the elements s with c(g, s) = 1 for all g, a subgroup.
-/

namespace New.Heisenberg.IsVacuum

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Heisenberg.Rep _root_.ContinuousLinearMap

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {e : W → ℂ} [he : IsVacuum H μ e]
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (B : H.MultiplierAction μ e G c) (A : H.MultiplierAction μ e G) (g h k : G)
  (x : W) (v w : Model H)

/-! ### The operators of an action with a cocycle -/

/-! ### The Weil representation -/

attribute [local semireducible] _root_.GRHReadable.New.Heisenberg.IsVacuum.weilRep in
/-- Let `A` be a multiplier action of `G` on the vacuum datum (`H`, `μ`, `e`) with cocycle 1 and
multiplier `A.Δ`, and let ω = `weilRep A` be its Weil representation on the model space of `e`. If
`g` preserves the vacuum function, that is e(g • y) = e(y) for all `y`, then `g` acts by
substitution up to its multiplier: for every model vector `v`, `(ω g v) x = Δ g * v (g⁻¹ x)`. -/
lemma weilRep_apply_of_vacuum_smul (hg : ∀ y : W, e (g • y) = e y) (x : W) :
    weilRep A g v x = A.Δ g * v (g⁻¹ • x) := by
  -- Substituting `g` in the kernel turns the integral that defines `ω g v` at `x` into the
  -- reproducing identity of `v` at `g⁻¹ x`.
  have h_kernel (y : W) :
      H.β (g • y) x * e (x - g • y) = H.β y (g⁻¹ • x) * e (g⁻¹ • x - y) := by
    rw [← A.beta_smul g y, ← hg (g⁻¹ • x - y), smul_sub, smul_inv_smul]
  calc weilRep A g v x
    _ = A.Δ g * ∫ y : W, v y * (H.β (g • y) x * e (x - g • y)) ∂μ :=
      weilRep_apply_eq_integral A g x v
    _ = A.Δ g * ∫ y : W, v y * (H.β y (g⁻¹ • x) * e (g⁻¹ • x - y)) ∂μ := by simp_rw [h_kernel]
    _ = A.Δ g * v (g⁻¹ • x) := by rw [v.integral_mul_beta_mul_eq (g⁻¹ • x)]

end New.Heisenberg.IsVacuum

/-!
## Orthogonal sums, tensor products of model vectors and Wiener's bound

* `New.Heisenberg.IsVacuum.wiener_bound`: a sum of coefficients along a group homomorphism into `W₁`
  is bounded by the number of terms that fall in a fixed compact set, times a constant `M` and the
  norm of the model vector `v`.
* `New.Heisenberg.OrthogonalSum.tmul`: the tensor product of model vectors, a product of functions.
  It is multiplicative for norms and inner products (`New.Heisenberg.OrthogonalSum.norm_tmul`,
  `New.Heisenberg.OrthogonalSum.modelInner_tmul`).
* `New.Heisenberg.OrthogonalSum.weilRep_tmul`, `New.Heisenberg.Rep.integrated_tmul`: the tensor
  product is compatible with the Weil representation and with the integrated action.
-/

/-!
## Transport of the model along a linear or conjugate linear isomorphism

Let `e`, `e'` be vacua (`New.Heisenberg.IsVacuum`) for Heisenberg cocycles on `W`, `W'`, and let
`φ : W' ≃ W` be an isomorphism of topological groups that matches the vacua and matches the cocycles
up to `σ`, the identity or the conjugation of `ℂ`. `New.Heisenberg.IsVacuum.transport` is the
`σ`-semilinear map `v ↦ σ ∘ v ∘ φ` between the models `New.Heisenberg.IsVacuum.Model` (integrable
functions reproduced by the vacuum kernel); `New.Heisenberg.IsVacuum.map_integral_and_map_vacuum` is
the change of variables behind it.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.FieldsAndPlaces
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsGaloisGroupRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdAddChar_toAdele _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The parameters q₀ and d, the field E = K(ζ), its infinite places and its roots of unity

Fix a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. Let `K = ℚ(√-d)`, and let
`E = K(ζ)` with `ζ` of order `q₁ = q₀ * towerDeg s`. The file counts the places, describes how they
act on `ζ`, shows that every root of unity of `E` is a power of `ζ`, and writes norms from `E` to
`K` as products over the embeddings `Φ v`. In the comments `c = ⌊log₃ s⌋ + 5`, so that
`towerDeg s = 3^c 2^s`, `φ` is Euler's totient function, and `P.Φ s` is the type of infinite places
of `E`.

## Main definitions and results

* `New.Parameters`: a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. Then `d ≡ 7 mod 8`
  and `(p / d) = 1` for each prime `p ∣ q₁` (`New.Parameters.chiK_eq_one_of_dvd`).
* `New.Parameters.irreducible_cyclotomic`: the cyclotomic polynomial of order `q₁` is irreducible
  over `K`, so `Gal(E/K) = (ℤ/q₁)ˣ`. `E` embeds in `ℚ(ζ_{q₁ d})`, hence is abelian over `ℚ`.
* `New.Parameters.galOfPlace`, `New.Parameters.placeMulEquiv`: the infinite places of `E` form a
  group, identified with `Gal(E/K)` and `(ℤ/q₁)ˣ`. Composing a fixed embedding of `E` in `ℂ` over
  `K` with these automorphisms gives one embedding for each infinite place, the CM type of `E`.
* `New.Parameters.numInfPlaces_E`, `New.Parameters.card_placeClass_eq_one_eq_towerDeg`: there are
  `towerDeg s * φ(q₀)` places, `towerDeg s` of them of class `1` modulo `q₀`; this rests on
  `cyclotomic q₁ = (cyclotomic q₀)(X ^ towerDeg s)` (`New.Parameters.expand_towerDeg_cyclotomic`).
* `New.Parameters.exists_zeta_pow_eq`: every root of unity of `E` is a power of `ζ`.
* `New.Parameters.prod_phi_eq_norm`: the product of the images of `y` under the `K`-embeddings `Φ v`
  of `E` in `ℂ` is the norm of `y` from `E` to `K`.

The basic facts on the field `E` are proved in `Lib` or in
`New.Derivatives.Field.PrimeDecomposition`:
* the ring of integers: `New.Parameters.adjoin_betaKInE_zetaInt_eq_top`, in the latter file;
* the different of `E` over its real subfield and the places fixed by conjugation:
  `New.differentIdeal_eq_top_of_add_star_eq_one`, `New.two_notMem_of_star_eq` and
  `New.exists_sq_eq_q_of_star_eq` in `Lib`, `New.Parameters.natCast_eq_neg_one_of_star_eq` in the
  latter file.

Notions from other files:
* `New.chiK d` is the Legendre symbol `(· / d)`, the character of `ℚ(√-d)` for `d ≡ 3 mod 4`.
* `New.CMType E` is a choice, for each infinite place of the CM field `E`, of an embedding in `ℂ`
  that induces it; `Φ v` is the embedding chosen at `v`.
-/

noncomputable section

/-!
## The parameters q₀, d, the field E and its group Φ of infinite places

* `New.Parameters.q₂` and `New.Parameters.bigOmega`: the number `(q₀ d) ^ (s + 6)`, and a real
  constant built from `L'/L(1, χ_K)` and the root discriminant of `E`.
-/

section Parameters

open _root_.NumberField _root_.Polynomial _root_.IsCyclotomicExtension _root_.jacobiSym _root_.NumberField.InfinitePlace _root_.IsAlgClosed _root_.Polynomial.cyclotomic _root_.NeZero _root_.IsMulCommutative

namespace New.Parameters

variable (P : Parameters) (s : ℕ)

/-! ### The fields `K` and `E` -/

/-- Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural
number. For `P.q₁ s = q₀ * towerDeg s`, the cyclotomic polynomial of order `P.q₁ s` is irreducible
over the quadratic field `P.K = ℚ(√-d)`. -/
lemma irreducible_cyclotomic : Irreducible (cyclotomic (P.q₁ s) P.K) := by
  -- Embed `K` in `M = ℚ(ζ_d)` and prove irreducibility over `M`: as `q₁` is prime to `d`, the field
  -- `L = M(ζ_{q₁})` has degree at least `φ(d) φ(q₁)` over `ℚ`, so at least `φ(q₁)` over `M`.
  let M : IntermediateField ℚ Ω := cycloField P.d
  let L : Type := CyclotomicField (P.q₁ s) M
  have hζ : IsPrimitiveRoot (zeta (P.q₁ s) M L) (P.q₁ s) := zeta_spec (P.q₁ s) M L
  have h_deg : P.d.totient * (P.q₁ s).totient ≤ P.d.totient * Module.finrank M L := by
    rw [← IsCyclotomicExtension.Rat.finrank P.d M, Module.finrank_mul_finrank,
      IsCyclotomicExtension.Rat.finrank P.d M]
    exact totient_mul_totient_le_finrank _ _ (P.coprime_q₁_d s) hζ
      ((zeta_spec P.d ℚ M).map_of_injective (algebraMap M L).injective)
  have h_finrank : Module.finrank M L = (minpoly M (zeta (P.q₁ s) M L)).natDegree := by
    simp [(hζ.powerBasis M).finrank]
  -- Hence the cyclotomic polynomial is the minimal polynomial of `ζ_{q₁}` over `M`.
  have h_assoc : Associated (minpoly M (zeta (P.q₁ s) M L)) (cyclotomic (P.q₁ s) M) := by
    apply associated_of_dvd_of_natDegree_le (minpoly.dvd_iff.2 (aeval_zeta ..)) (monic ..).ne_zero
    rw [natDegree_cyclotomic, ← h_finrank]
    exact Nat.le_of_mul_le_mul_left h_deg (Nat.totient_pos.2 (NeZero.pos P.d))
  -- Irreducibility descends along the embedding of `K` in `M` given by the Gauss sum.
  refine (monic (P.q₁ s) P.K).irreducible_of_irreducible_map
    (QuadField.embOfPrimitiveRoot P.d (zeta_spec P.d ℚ M)).toRingHom (cyclotomic (P.q₁ s) P.K) ?_
  simpa using h_assoc.irreducible (minpoly.irreducible (.of_finite M _))

attribute [local grind] _root_.GRHReadable.New.Parameters
/-- A chosen ℚ-algebra embedding of E = K(ζ), ζ of order q₁, into the cyclotomic field
ℚ(ζ_{q₁d}). -/
def toCycloField {P : Parameters} {s : ℕ} : E P s →ₐ[ℚ] cycloField (P.q₁ s * P.d) :=
  have hζ := zeta_spec (P.q₁ s * P.d) ℚ (cycloField (P.q₁ s * P.d))
  -- `ζ ^ q₁` is a primitive `d`-th root of unity, so the Gauss sum embeds `K`.
  let := (QuadField.embOfPrimitiveRoot P.d (hζ.pow NeZero.one_le rfl)).toAlgebra
  -- `ζ ^ d` is a primitive `q₁`-th root of unity: the cyclotomic polynomial of order `q₁` splits.
  (SplittingField.lift _ (by
    simp [cyclotomic_eq_prod_X_sub_primitiveRoots (hζ.pow one_le (mul_comm ..))])).toRatAlgHom

instance instIsAbelianGaloisRatE : IsAbelianGalois ℚ (P.E s) := (isAbelianGalois {P.q₁ s * P.d} ..).of_algHom toCycloField

instance instIsAbelianGaloisSubtypeComplexMemIntermediateFieldRatKE : IsAbelianGalois P.K (P.E s) := .tower_top ℚ ..

/-! ### The infinite places of `E` as a group -/

/-- The infinite places of E form a commutative group. The law is transported from Gal(E/K) along
the bijection that sends g to the place of a fixed embedding of E over K composed with g. -/
instance instCommGroupΦ : CommGroup (P.Φ s) :=
  (Equiv.ofBijective (fun g : Gal(P.E s/P.K) ↦ InfinitePlace.mk (lift.comp g.toAlgHom).toRingHom)
    (by
      refine ⟨fun g g' h ↦ AlgEquiv.ext fun x ↦ ?_, fun w ↦ ?_⟩
      · exact lift.injective (AlgHom.congr_fun (P.algHom_eq_of_mk_eq s h) x)
      · -- All infinite places of `E` lie above the one infinite place of `K`, so they are
        -- conjugate, and `g` sends the place of an embedding `φ` to that of `φ ∘ g⁻¹`.
        obtain ⟨g, hg⟩ : ∃ g : Gal(P.E s/P.K),
            g • InfinitePlace.mk (lift : P.E s →ₐ[P.K] ℂ).toRingHom = w :=
          exists_smul_eq_of_comap_eq (k := P.K) (by subsingleton)
        exact ⟨g⁻¹, hg⟩)).symm.commGroup

/-- The isomorphism v ↦ σ_v from the group of infinite places of E to Gal(E/K). The place that
corresponds to a in (ℤ/q₁)^× goes to the automorphism ζ ↦ ζ^a. -/
def galOfPlace : P.Φ s ≃* Gal(P.E s/P.K) := Equiv.mulEquiv _

/-- The group isomorphism from the group of infinite places of E to (ℤ/q₁)^×. It is the composite of
`New.Parameters.galOfPlace` with the isomorphism Gal(E/K) ≅ (ℤ/q₁)^× given by the action on ζ. -/
def placeMulEquiv : P.Φ s ≃* (ZMod (P.q₁ s))ˣ :=
  (P.galOfPlace s).trans (autEquivPow (P.E s) (P.irreducible_cyclotomic s))

/-- The infinite place of E named by the class of the integer ν modulo q₁ if ν is prime to q₁, and
the identity place otherwise. -/
def placeOfInt (ν : ℤ) : P.Φ s :=
  if h : IsUnit (Int.cast ν) then (P.placeMulEquiv s).symm h.unit else 1

/-- For a divisor m of q₁, the homomorphism from the group of infinite places of E, identified with
(ℤ/q₁)^×, to (ℤ/m)^× given by reduction modulo m. -/
def placeClass {s m : ℕ} (d : m ∣ P.q₁ s) : P.Φ s →* (ZMod m)ˣ :=
  (ZMod.unitsMap d).comp (P.placeMulEquiv s).toMonoidHom

/-- The CM type of E: the embedding at the place v is a fixed embedding of E over K composed with
the automorphism `New.Parameters.galOfPlace` s v. -/
instance instCMTypeE : CMType (P.E s) where
  Φ v := (lift.comp (P.galOfPlace s v).toAlgHom).toRingHom
  mk_Φ := (P.galOfPlace s).left_inv

/-- For each infinite place `v` of `E`, the embedding `Φ v` of `E` into `ℂ` chosen at `v` restricts
on `K` to the inclusion of `K` in `ℂ`: `Φ v (algebraMap K E x) = x`. -/
@[simp]
lemma phi_algebraMap (v : InfinitePlace (P.E s)) (x : P.K) :
    Φ v (algebraMap P.K (P.E s) x) = x := by simp [Φ]

end New.Parameters

end Parameters

/-!
## The order of Φ, classes of places and the action on roots of unity

`New.Parameters.placeClass` is the class of a place modulo a divisor of `q₁`, and
`New.Parameters.placeOfInt` is the place named by an integer prime to `q₁` (the identity for other
integers).

* `New.Parameters.galOfPlace_zeta`, `New.Parameters.galOfPlace_placeOfInt_zeta`: a place acts on `ζ`
  by raising it to the power that names it.
-/

section InfinitePlaces

open _root_.IsCyclotomicExtension _root_.GRHReadable.Finset _root_.Finset _root_.Polynomial _root_.Complex _root_.Fintype _root_.ZMod _root_.NeZero

namespace New.Parameters

variable {P : Parameters} {s : ℕ}

/-- If the prime `p` divides `N`, then substituting `X ^ (p ^ k)` in the cyclotomic polynomial of
order `N` gives that of order `N p ^ k`, over any commutative ring `R`. -/
lemma expand_pow_cyclotomic {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N) (k : ℕ) (R : Type*)
    [CommRing R] : expand R (p ^ k) (cyclotomic N R) = cyclotomic (N * p ^ k) R := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- One more factor `p`: substituting `X ^ p` in `cyclotomic M` gives `cyclotomic (M p)` for
    -- `p ∣ M = N p ^ k`.
    rw [pow_succ', expand_mul, ih, cyclotomic_expand_eq_cyclotomic hp (hpN.mul_right _)]
    ring_nf

lemma expand_towerDeg_cyclotomic :
    expand ℂ (towerDeg s) (cyclotomic P.q₀ ℂ) = cyclotomic (P.q₁ s) ℂ := by
  -- `towerDeg s` is a power of 3 times a power of 2, and both primes divide `q₀`.
  rw [q₁, towerDeg, expand_mul, expand_pow_cyclotomic Nat.prime_two P.two_dvd_q₀,
    expand_pow_cyclotomic Nat.prime_three (P.three_dvd_q₀.mul_right _), mul_right_comm, mul_assoc]

/-- The number of infinite places `Core.numInfPlaces` of E = K(ζ), ζ of order q₁ = 3^c 2^s q₀, is
3^c 2^s φ(q₀), where 3^c 2^s = `New.towerDeg` s and φ is Euler's totient function. -/
lemma numInfPlaces_E (s : ℕ) : Core.numInfPlaces (P.E s) = towerDeg s * P.q₀.totient := by
  -- The places correspond to `(ZMod q₁)ˣ`; compare degrees in `expand_towerDeg_cyclotomic`.
  have h_deg : (P.q₁ s).totient = P.q₀.totient * towerDeg s := by
    simp [← natDegree_cyclotomic _ ℂ, ← expand_towerDeg_cyclotomic, natDegree_expand]
  simp [card_congr (P.placeMulEquiv s).toEquiv, h_deg, mul_comm]

lemma isPrimitiveRoot_zeta : IsPrimitiveRoot (P.ζ s) (P.q₁ s) := zeta_spec ..

/-! ### The action on the root of unity, and places named by integers -/

/-- The embedding `Φ (v * v')` at the place `v * v'` is `Φ v` composed with the automorphism
`P.galOfPlace s v'` of `P.E s` attached to `v'`: `Φ (v * v') x = Φ v (P.galOfPlace s v' x)`. -/
lemma phi_mul (v v' : P.Φ s) (x : P.E s) : Φ (v * v') x = Φ v (P.galOfPlace s v' x) := by simp [Φ]

/-- The involution `star` of the CM field `E` inverts `ζ`. -/
@[simp]
lemma star_zeta : star (P.ζ s) = (P.ζ s)⁻¹ := by
  -- Under an embedding in `ℂ` a root of unity has norm `1`, so its inverse is its conjugate.
  have h_norm : ‖Φ 1 (P.ζ s)‖ = 1 :=
    (isPrimitiveRoot_zeta.map_of_injective (Φ 1).injective).norm'_eq_one out
  exact (Φ 1).injective (by simp [inv_eq_conj h_norm])

/-- The automorphism attached to the place `v` raises `ζ` to the residue modulo `q₁` that names
`v`, that is, the image of `v` in `(ℤ/q₁)ˣ` under `New.Parameters.placeMulEquiv`. -/
lemma galOfPlace_zeta (v : P.Φ s) :
    P.galOfPlace s v (P.ζ s) = P.ζ s ^ (P.placeMulEquiv s v : ZMod (P.q₁ s)).val := by
  simp [placeMulEquiv, ζ]

lemma two_pow_dvd_q₁ : 2 ^ (s + 1) ∣ P.q₁ s :=
  (dvd_of_eq (pow_succ' 2 s)).trans (mul_dvd_mul P.two_dvd_q₀ (dvd_mul_left _ _))

/-- The `i`-th power of the place named by `ν` is the place named by `ν ^ i`. This holds also for
`ν` not prime to `q₁`, when both sides are the identity place. -/
lemma placeOfInt_pow {ν : ℤ} (i : ℕ) : P.placeOfInt s ν ^ i = P.placeOfInt s (ν ^ i) := by
  by_cases h_unit : IsUnit (ν : ZMod (P.q₁ s))
  · have h_eq : (h_unit.pow i).unit = h_unit.unit ^ i := Units.ext (by simp)
    simp [placeOfInt, h_unit, h_unit.pow i, h_eq]
  · cases i <;> simp [placeOfInt, h_unit]

/-- For `ν` prime to `q₀`, the place named by `ν` (`New.Parameters.placeOfInt`) corresponds to the
residue of `ν` under the isomorphism of the group of places with `(ℤ/q₁)ˣ`. -/
lemma placeMulEquiv_placeOfInt {ν : ℤ} (h_cop : IsCoprime ν P.q₀) :
    (P.placeMulEquiv s (P.placeOfInt s ν) : ZMod (P.q₁ s)) = ν := by
  -- `ν` is prime to `2` and `3`, which divide `q₀`, hence to `q₁ = q₀ 3 ^ c 2 ^ s`.
  have h_two : IsCoprime 2 ν := h_cop.symm.mono (mod_cast P.two_dvd_q₀) dvd_rfl
  have h_three : IsCoprime 3 ν := h_cop.symm.mono (mod_cast P.three_dvd_q₀) dvd_rfl
  have h_unit : IsUnit (ν : ZMod (P.q₁ s)) := by
    simp [towerDeg, coe_int_isUnit_iff_isCoprime, IsCoprime.mul_left_iff, IsCoprime.pow_left,
      h_cop.symm, h_two, h_three]
  simp [placeOfInt, h_unit]

/-- For `ν` prime to `q₀`, the place named by `ν` (`New.Parameters.placeOfInt`) has class `ν` modulo
each divisor `m` of `q₁`, `placeClass` being the reduction to `(ℤ/m)ˣ` of `(ℤ/q₁)ˣ`. -/
lemma placeClass_placeOfInt {ν : ℤ} (h_cop : IsCoprime ν P.q₀) {m : ℕ} {h_dvd : m ∣ P.q₁ s} :
    (P.placeClass h_dvd (P.placeOfInt s ν) : ZMod m) = ν := by
  simp [placeClass, unitsMap_val, placeMulEquiv_placeOfInt h_cop, h_dvd]

/-- For an integer ν prime to q₀, the element of Gal(E/K) attached to the infinite place named by ν
(`New.Parameters.placeOfInt`) sends the chosen primitive q₁-th root of unity ζ to ζ^ν. -/
lemma galOfPlace_placeOfInt_zeta {ν : ℤ} (h_cop : IsCoprime ν P.q₀) :
    P.galOfPlace s (P.placeOfInt s ν) (P.ζ s) = P.ζ s ^ ν := by
  -- The exponent in `galOfPlace_zeta` is `ν % q₁`, and `ζ ^ q₁ = 1`.
  calc P.galOfPlace s (P.placeOfInt s ν) (P.ζ s) = P.ζ s ^ (ν % (P.q₁ s : ℤ)) := by
        rw [galOfPlace_zeta, placeMulEquiv_placeOfInt h_cop, ← zpow_natCast, val_intCast]
    _ = P.ζ s ^ ν := by
        rw [Int.emod_def, zpow_sub₀ (isPrimitiveRoot_zeta.ne_zero (NeZero.ne _)), zpow_mul,
          isPrimitiveRoot_zeta.zpow_eq_one, one_zpow, div_one]

/-- For parameters `P`, no power of the prime `d` is congruent to `-1` modulo `q₀`. As `d` is odd
and `q₀` divides `2 (d + 1)` but not `d + 1`, we have `d ^ 2 = 1` in `ZMod q₀`, and the powers `1`
and `d` of `d` both differ from `-1`. -/
lemma d_pow_ne_neg_one (n : ℕ) : (P.d : ZMod P.q₀) ^ n ≠ -1 := by
  -- In `ZMod q₀` we have `2 (d + 1) = 0` and `d + 1 ≠ 0`, with `d = 2 w + 1` odd. So `d ^ 2 = 1`,
  -- and the powers of `d` are `1` and `d`, both different from `-1`.
  obtain ⟨w, hw⟩ : Odd P.d := P.d_prime.odd_of_ne_two (P.sixty_four_lt_d.trans' (by norm_num)).ne'
  have hd : (P.d : ZMod P.q₀) = 2 * w + 1 := by simp [hw]
  have h_zero : 2 * (P.d + 1 : ZMod P.q₀) = 0 :=
    mod_cast (natCast_eq_zero_iff _ _).2 P.q₀_dvd_and_not_dvd.1
  have h_ne : (P.d + 1 : ZMod P.q₀) ≠ 0 :=
    mod_cast (natCast_eq_zero_iff _ _).not.2 P.q₀_dvd_and_not_dvd.2
  have h_sq : (P.d : ZMod P.q₀) ^ 2 = 1 := by linear_combination (P.d + 1) * hd + w * h_zero
  induction n using Nat.twoStepInduction with
  | zero =>
    -- If `1 = -1` then `2 = 0`, so `d + 1 = 2 (w + 1) = 0`.
    exact fun h_one ↦ h_ne (by linear_combination hd + (w + 1) * h_one)
  | one => exact fun h_one ↦ h_ne (by linear_combination h_one)
  | more n ih _ => simpa [pow_add, h_sq] using ih

/-- Let `ν` be an integer and suppose `q₀ ∣ q₁`. The place `P.placeOfInt s ν` of `E` is the one that
corresponds to `ν mod q₁` under the isomorphism of the group of places with `(ℤ/q₁)ˣ` if `ν` is a
unit modulo `q₁`, and the identity place otherwise; `P.placeClass h_dvd` reduces the element of
`(ℤ/q₁)ˣ` of a place modulo `q₀`. This class is `-1` if and only if `ν ≡ -1` modulo `q₀`. -/
@[simp]
lemma placeClass_placeOfInt_eq_neg_one_iff {ν : ℤ} (h_dvd : P.q₀ ∣ P.q₁ s) :
    P.placeClass h_dvd (P.placeOfInt s ν) = -1 ↔ (ν : ZMod P.q₀) = -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- If `ν` is no unit mod `q₁` then `P.placeOfInt s ν = 1`, whose class is `1 ≠ -1`.
    have h_val : (if IsUnit (ν : ZMod (P.q₁ s)) then (ν : ZMod P.q₀) else 1) = -1 := by
      simpa [placeOfInt, apply_dite, placeClass, Units.ext_iff, unitsMap_val] using h
    split_ifs at h_val
    · exact h_val
    · exact absurd h_val (by simpa using P.d_pow_ne_neg_one 0)
  · have h_cop : IsCoprime ν P.q₀ := ((coe_int_isUnit_iff_isCoprime ..).1 (by simp [h])).symm
    simp [Units.ext_iff, placeClass_placeOfInt h_cop, h]

end New.Parameters

end InfinitePlaces

/-! ## Roots of unity of E and norms to K -/

namespace New.Parameters

variable {P : Parameters} {s : ℕ}

/-- For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y`
(element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. -/
lemma exists_zeta_pow_eq {y : P.E s} (hy : IsOfFinOrder y) : ∃ k < P.q₁ s, ζ P s ^ k = y := by
  -- Embed `E` in `ℚ(ζ_{q₁ d})` to get `y ^ (q₁ d) = 1`. If `y ^ q₁ ≠ 1`, then `E` contains
  -- primitive roots of unity of orders `q₁` and `d`, which is too much for its degree.
  refine isPrimitiveRoot_zeta.eq_pow_of_pow_eq_one ?_
  by_contra h_ne
  have : NeZero (orderOf y) := ⟨hy.orderOf_pos.ne'⟩
  -- The roots of unity of `ℚ(ζ_{q₁ d})` form a group of order `q₁ d`, this number being even.
  have h_dvd : orderOf y ∣ P.q₁ s * P.d := by
    simpa [IsCyclotomicExtension.Rat.torsionOrder_eq (n := P.q₁ s * P.d), parity_simps,
      even_iff_two_dvd.2 P.two_dvd_q₀] using NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot
        ((IsPrimitiveRoot.orderOf y).map_of_injective toCycloField.injective)
  -- As `d` is prime and `y ^ q₁ ≠ 1`, the order of `y ^ q₁` is exactly `d`.
  have h_prim : IsPrimitiveRoot (y ^ P.q₁ s) P.d :=
    .iff_orderOf.2 (orderOf_eq_prime (by rwa [← pow_mul, ← orderOf_dvd_iff_pow_eq_one]) h_ne)
  -- `φ(d) φ(q₁) ≤ [E : ℚ] = 2 φ(q₁)`, while `64 < d`.
  have h_finrank : Module.finrank ℚ (P.E s) = 2 * (P.q₁ s).totient := by
    simp [finrank_eq_two_mul_card_infinitePlace, Fintype.card_congr (P.placeMulEquiv s).toEquiv]
  have h_mul : P.d.totient * (P.q₁ s).totient ≤ 2 * (P.q₁ s).totient :=
    (totient_mul_totient_le_finrank _ _ (P.coprime_q₁_d s) isPrimitiveRoot_zeta h_prim).trans
      h_finrank.le
  rw [Nat.totient_prime P.d_prime] at h_mul
  have h_le : P.d - 1 ≤ 2 := Nat.le_of_mul_le_mul_right h_mul (Nat.totient_pos.2 (NeZero.pos _))
  exact absurd P.sixty_four_lt_d (by omega)

/-- The norm of `ζ` from `E` to `K` is `1`, as `q₁ ≠ 2`. -/
lemma norm_zeta_eq_one : Algebra.norm P.K (ζ P s) = 1 := by
  have h_le : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_q₀.mul_right _)
  exact isPrimitiveRoot_zeta.norm_eq_one (by omega) (P.irreducible_cyclotomic s)

/-- Let `Φ v` be the embedding of `E` in `ℂ` chosen at the infinite place `v`: it induces `v` and
fixes `K = ℚ(√-d)`, and each `K`-embedding of `E` is `Φ v` for exactly one place `v`. The product
over all `v` of the images `Φ v y` is the norm of `y` from `E` to `K`, seen in `ℂ`. -/
lemma prod_phi_eq_norm {y : P.E s} :
    ∏ v : NumberField.InfinitePlace (P.E s), Φ v y = Algebra.norm P.K y := by
  -- The norm is the product of the Galois conjugates `galOfPlace v y`; apply the embedding `Φ 1`,
  -- which fixes `K` and carries `galOfPlace v y` to `Φ v y`.
  have h_conj (v : P.Φ s) : Φ v y = Φ 1 (P.galOfPlace s v y) := by simpa using phi_mul 1 v y
  have h_norm : algebraMap P.K (P.E s) (Algebra.norm P.K y) = ∏ v, P.galOfPlace s v y := by
    rw [Algebra.norm_eq_prod_automorphisms]
    exact ((P.galOfPlace s).toEquiv.prod_comp (· y)).symm
  simp [← phi_algebraMap P s 1 (Algebra.norm P.K y), h_norm, h_conj]

end New.Parameters

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Field.PrimeDecomposition
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdAddChar_toAdele _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Different and prime decomposition of the CM field E = K(ζ)

Let `K = ℚ(√-d) ⊆ ℂ` and `E = P.E s = K(ζ)`, with `ζ` a primitive root of unity of order `q₁`.
`star` is complex conjugation on `E`. This file computes the different of `E`, gives it a purely
imaginary generator, and describes how the primes `p ∤ q₁ d` decompose in `E`. The infinite
places `v` of `E` form a group isomorphic to `Gal(E/K)` and to `(ℤ/q₁)ˣ`, and `v • w` is the
pullback of a finite place `w` along the automorphism `P.galOfPlace s v`. In the comments P'(ζ)
stands for `New.Parameters.relDifferentGen`, the value at `ζ` of the derivative of the cyclotomic
polynomial of order `q₁`; this letter P is not the parameters.

## Main definitions and results

* `New.Parameters.deltaE`, `New.Parameters.star_deltaE`,
  `New.Parameters.differentIdeal_eq_span_deltaE`: the imaginary generator of the different of `E`.
* `New.Parameters.smul_eq_iff_exists_frobElem_pow`: for a prime `p ∤ q₁ d` and `w` above `p`, the
  place `v` sends `w` to `w` exactly when `(v, 1)` is a power of the Frobenius element
  `New.Parameters.frobElem` in the monoid `P.Φ s × ℤ`, and to `w̄` exactly when `(v, -1)` is. For
  such `p`, `New.Parameters.q_eq_pow_orderOf_frobElem` gives the norm of `w`.

Notions from other files:
* `New.Parameters`: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`.
* `New.Parameters.q₁`: the number `q₁ = 3 ^ c * 2 ^ s * q₀`, with `c = ⌊log₃ s⌋ + 5`.
* `New.Parameters.Φ`: `P.Φ s` is the group of infinite places of `E`. It is distinct from the bare
  `Φ` of the CM type of `E` (`New.CMType`): `Φ v : E →+* ℂ` is the embedding over `K` inducing `v`.
-/

noncomputable section

namespace New.Parameters

/-!
## Action of automorphisms of ℂ over K on the infinite places of E

An automorphism `σ` of `ℂ` over `K` permutes the embeddings `Φ v` of `E = P.E s` over `K`, which are
indexed by the infinite places `v`.
-/

/-!
## The different of E and an imaginary generator

A primitive `q₁`-th root of unity generates `𝓞 E` over `𝓞 K`, and P'(ζ) generates the different of
`E/K`.
-/

section Different

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Finset _root_.Finset _root_.IntermediateField _root_.IsCyclotomicExtension _root_.NumberField _root_.Polynomial _root_.Algebra _root_.Ideal.Algebra _root_.NumberField.InfinitePlace _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.NeZero _root_.GRHReadable.New.QuadField _root_.algebraMap _root_.NumberField.RingOfIntegers.algebraMap

variable {P : Parameters} {s : ℕ} {z : 𝓞 (E P s)}

/-! ### The integers `ζ`, `(1 + √-d) / 2` and `√-d` of `E`, and a root of unity of order `5040` -/

/-- The chosen primitive `q₁`-th root of unity as an element of `𝓞 E`. -/
abbrev zetaInt (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (isPrimitiveRoot_zeta (P := P) (s := s)).toInteger

@[simp]
lemma coe_zetaInt : P.zetaInt s = P.ζ s := rfl

lemma isPrimitiveRoot_zetaInt : IsPrimitiveRoot (P.zetaInt s) (P.q₁ s) :=
  isPrimitiveRoot_zeta.toInteger_isPrimitiveRoot

/-- The number `β_K = (1 + √-d) / 2` as an integer of `E`. -/
abbrev betaKInE (P : Parameters) (s : ℕ) : 𝓞 (E P s) := betaK P.d

/-- The integer `√-d = 2 β_K - 1` of `K`, as an element of `𝓞 E`. -/
def sqrtNegDInE (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  algebraMap (𝓞 (K P)) (𝓞 (E P s)) (sqrtNegDInt P.d)

/-- The element `√-d` of `𝓞 E` is the image in `E` of `sqrtNegD P.d`, the square root `√-d` in the
quadratic field `QuadField P.d = ℚ(√-d)`, which is `P.K`. -/
@[simp]
lemma coe_sqrtNegDInE :
    (P.sqrtNegDInE s).val = algebraMap (QuadField P.d) (P.E s) (sqrtNegD P.d) := by
  change algebraMap P.K (P.E s) (sqrtNegDInt P.d).val = algebraMap P.K (P.E s) (sqrtNegD P.d)
  simp [two_mul]

lemma star_sqrtNegDInE : star (P.sqrtNegDInE s) = -P.sqrtNegDInE s :=
  ext (by simp [← map_star_CM])

/-- The conjugate of `ζ ^ c` is its inverse in `𝓞 E`, for the root of unity `ζ = zetaInt`. -/
lemma star_zetaInt_pow_mul_zetaInt_pow_eq_one (c : ℕ) :
    star (P.zetaInt s) ^ c * P.zetaInt s ^ c = 1 :=
  ext (by simp [isPrimitiveRoot_zeta.ne_zero, ne])

lemma sqrtNegDInE_sq : P.sqrtNegDInE s ^ 2 = -P.d := by
  rw [sqrtNegDInE, ← map_pow, sqrtNegDInt_sq, map_neg, map_natCast]

lemma sqrtNegDInE_dvd_d : P.sqrtNegDInE s ∣ P.d :=
  ⟨-P.sqrtNegDInE s, by rw [mul_neg, ← sq, sqrtNegDInE_sq, neg_neg]⟩

/-- The different of `K`, extended to `𝓞 E`, is generated by `√-d`. -/
lemma map_differentIdeal_eq_span_sqrtNegDInE :
    (differentIdeal ℤ (𝓞 P.K)).map (algebraMap (𝓞 P.K) (𝓞 (P.E s))) = span {P.sqrtNegDInE s} := by
  rw [(different_eq_span_and_adjoin_betaK P.d).1, map_span, Set.image_singleton, sqrtNegDInE]

/-- `β_K β̄_K = (d + 1) / 4` in `𝓞 E`, with `β̄_K = 1 - β_K`. -/
lemma betaKInE_mul_one_sub (P : Parameters) (s : ℕ) :
    betaKInE P s * (1 - P.betaKInE s) = (((P.d + 1) / 4 : ℕ) : 𝓞 (P.E s)) := by
  simpa using congrArg (algebraMap (𝓞 P.K) (𝓞 (P.E s))) (betaK_mul_one_sub P.d)

/-- `β_K + β̄_K = 1`: the complex conjugate of `β_K` in `𝓞 E` is `1 - β_K`. -/
lemma star_betaKInE (P : Parameters) (s : ℕ) : star (betaKInE P s) = 1 - P.betaKInE s := by
  have h_star : 2 * star (P.betaKInE s) - 1 = -(2 * P.betaKInE s - 1) := by
    simpa [sqrtNegDInE, map_ofNat] using star_sqrtNegDInE (P := P) (s := s)
  exact mul_left_cancel₀ two_ne_zero (by linear_combination h_star)

/-- The field `E` contains a primitive root of unity of order `5040`. -/
instance instHasPrimitiveRoot5040E : HasPrimitiveRoot5040 (P.E s) where
  exists_primitive_root := by
    -- `5040` divides `18480 * 3`, hence `q₁`; take the power `q₁ / 5040` of `ζ`
    have h_three : 3 ∣ towerDeg s := (dvd_pow_self 3 (Nat.succ_ne_zero _)).mul_right _
    have h_dvd : 5040 ∣ P.q₁ s := .trans (by norm_num) (mul_dvd_mul P.dvd_q₀ h_three)
    exact ⟨P.ζ s ^ (P.q₁ s / 5040), isPrimitiveRoot_zeta.pow one_le (Nat.div_mul_cancel h_dvd).symm⟩

/-! ### The different of `E/K` at a primitive `q₁`-th root of unity -/

/-- The derivative of the cyclotomic polynomial of level `q₁`, evaluated at a primitive `q₁`-th
root of unity `z ∈ 𝓞 E`, divides `q₁` in `𝓞 E`. -/
lemma eval_derivative_cyclotomic_dvd_q₁ (hz : IsPrimitiveRoot z (P.q₁ s)) :
    (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z ∣ P.q₁ s := by
  -- Differentiate `X ^ q₁ - 1 = f * Q` at the root `z` of `f` and multiply by `z`.
  set f : (𝓞 (P.E s))[X] := cyclotomic (P.q₁ s) (𝓞 (P.E s))
  have h_root : f.eval z = 0 := hz.isRoot_cyclotomic one_le
  obtain ⟨Q, hQ⟩ : f ∣ X ^ P.q₁ s - 1 := cyclotomic.dvd_X_pow_sub_one _ _
  refine ⟨Q.eval z * z, ?_⟩
  calc (P.q₁ s : 𝓞 (P.E s)) = (X ^ P.q₁ s - 1 : (𝓞 (P.E s))[X]).derivative.eval z * z := by
        simp [derivative_pow, mul_assoc, pow_sub_one_mul, hz.pow_eq_one, ne]
    _ = f.derivative.eval z * (Q.eval z * z) := by simp [hQ, h_root, mul_assoc]

/-- Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. The different of `ℚ(z)`, extended to `𝓞 E`,
is generated by the value at `z` of the derivative of the cyclotomic polynomial of level `q₁`.

This is the Euler–Dedekind formula for the different of a monogenic extension, in the case of the
cyclotomic field `ℚ(z)` over `ℚ`, stated after extension of the ideal to `𝓞 E`. -/
lemma map_differentIdeal_adjoin_eq_span (hz : IsPrimitiveRoot z (P.q₁ s)) :
    (differentIdeal ℤ (𝓞 ℚ⟮z.val⟯)).map (algebraMap (𝓞 ℚ⟮z.val⟯) (𝓞 (P.E s))) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} := by
  have hz_val : IsPrimitiveRoot z.val (P.q₁ s) := hz.map_of_injective coe_injective
  have : IsCyclotomicExtension {P.q₁ s} ℚ ℚ⟮z.val⟯ :=
    hz_val.intermediateField_adjoin_isCyclotomicExtension _
  have h_gen : IsPrimitiveRoot (AdjoinSimple.gen ℚ z.val) (P.q₁ s) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.1 hz_val
  -- The conductor of `ℤ[z]` times the different of `ℚ(z)` is generated by the derivative of the
  -- minimal polynomial at `z`; the ring of integers of `ℚ(z)` is `ℤ[z]`, so the conductor is `⊤`.
  set g : 𝓞 ℚ⟮z.val⟯ := h_gen.toInteger
  have h_cond : conductor ℤ g * differentIdeal ℤ (𝓞 ℚ⟮z.val⟯) =
      span {aeval g (minpoly ℤ g).derivative} :=
    conductor_mul_differentIdeal ℤ ℚ _ g (adjoin_primitive_root_eq_top h_gen)
  have h_minpoly : cyclotomic (P.q₁ s) ℤ = minpoly ℤ g :=
    (cyclotomic_eq_minpoly h_gen one_le).trans (minpoly_coe g)
  have h_image : algebraMap (𝓞 ℚ⟮z.val⟯) (𝓞 (P.E s)) g = z := rfl
  rw [conductor_eq_top_of_adjoin_eq_top (Rat.adjoin_singleton_eq_top h_gen), top_mul] at h_cond
  rw [h_cond, ← h_minpoly, map_span, Set.image_singleton, ← aeval_algebraMap_apply, h_image,
    ← eval_map_algebraMap, ← derivative_map, map_cyclotomic]

/-- Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity, and `y` the value at `z` of the derivative
of the cyclotomic polynomial of level `q₁`. Then the ideal `(y)` divides the different of `E/K`. -/
lemma span_derivative_cyclotomic_dvd_differentIdeal (hz : IsPrimitiveRoot z (P.q₁ s)) :
    span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} ∣
      differentIdeal (𝓞 P.K) (𝓞 (P.E s)) := by
  -- `y` generates the different of `ℚ(z)` and is prime to `√-d`, which generates that of `K`.
  have h_coprime :
      IsCoprime (P.sqrtNegDInE s) ((cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z) :=
    (P.coprime_q₁_d s).symm.cast.mono sqrtNegDInE_dvd_d (eval_derivative_cyclotomic_dvd_q₁ hz)
  have h_coprime_different :
      IsCoprime ((differentIdeal ℤ (𝓞 P.K)).map (algebraMap (𝓞 P.K) (𝓞 (P.E s))))
        ((differentIdeal ℤ (𝓞 ℚ⟮z.val⟯)).map (algebraMap (𝓞 ℚ⟮z.val⟯) (𝓞 (P.E s)))) := by
    rwa [map_differentIdeal_eq_span_sqrtNegDInE, map_differentIdeal_adjoin_eq_span hz,
      isCoprime_span_singleton_iff]
  rw [← map_differentIdeal_adjoin_eq_span hz]
  exact IsDedekindDomain.map_differentIdeal_dvd_differentIdeal ℤ (𝓞 (P.E s)) (𝓞 P.K)
    (𝓞 ℚ⟮z.val⟯) h_coprime_different

/-- Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. The value at `z` of the derivative of the
cyclotomic polynomial of level `q₁` generates the different of `E/K`, and `𝓞 E = 𝓞 K[z]`. -/
lemma differentIdeal_eq_span_and_adjoin_eq_top (hz : IsPrimitiveRoot z (P.q₁ s)) :
    differentIdeal (𝓞 P.K) (𝓞 (P.E s)) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} ∧
    (𝓞 P.K)[z] = ⊤ := by
  have hz_val : IsPrimitiveRoot z.val (P.q₁ s) := hz.map_of_injective coe_injective
  have h_root : aeval z (cyclotomic (P.q₁ s) (𝓞 P.K)) = 0 := by
    rw [← eval_map_algebraMap, map_cyclotomic]
    exact hz.isRoot_cyclotomic one_le
  have h_deriv : aeval z (cyclotomic (P.q₁ s) (𝓞 P.K)).derivative =
      (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z := by
    rw [← eval_map_algebraMap, ← derivative_map, map_cyclotomic]
  exact differentIdeal_eq_span_of_dvd P.K (adjoin_primitive_root_eq_top hz_val) _ h_root h_deriv
    (span_derivative_cyclotomic_dvd_differentIdeal hz)

/-- The different of `E/K` is generated by the derivative of the cyclotomic polynomial of level
`q₁` evaluated at a primitive `q₁`-th root of unity `z ∈ 𝓞 E`. -/
lemma differentIdeal_eq_span_derivative_cyclotomic (hz : IsPrimitiveRoot z (P.q₁ s)) :
    differentIdeal (𝓞 P.K) (𝓞 (P.E s)) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} :=
  (differentIdeal_eq_span_and_adjoin_eq_top hz).1

lemma adjoin_eq_top_of_isPrimitiveRoot (hz : IsPrimitiveRoot z (P.q₁ s)) : (𝓞 P.K)[z] = ⊤ :=
  (differentIdeal_eq_span_and_adjoin_eq_top hz).2

/-- The ring of integers of `E` is `ℤ[β_K, ζ]`, where `β_K = (1 + √-d) / 2` and `ζ` is the primitive
root of unity of order `q₁`. -/
lemma adjoin_betaKInE_zetaInt_eq_top : adjoin ℤ {P.betaKInE s, P.zetaInt s} = ⊤ := by
  -- `𝓞 K = ℤ[β_K]` and `𝓞 E = 𝓞 K[ζ]`
  have h_quad : adjoin ℤ {betaK P.d} = ⊤ := (different_eq_span_and_adjoin_betaK P.d).2
  simpa [adjoin_eq_top_of_isPrimitiveRoot isPrimitiveRoot_zetaInt, Set.pair_comm] using
    (adjoin_eq_adjoin_union ℤ {betaK P.d} {P.zetaInt s} h_quad).symm

/-! ### Summary for a primitive root of unity -/

/-- Let `z` be a primitive `q₁`-th root of unity in `𝓞 E`, and `y` the derivative at `z` of the
cyclotomic polynomial of level `q₁`. Then `y` divides `q₁`, `y` generates the different of `E/K`,
and `z` generates `𝓞 E` over `𝓞 K`. -/
lemma relDifferent_spec (hz : IsPrimitiveRoot z (P.q₁ s)) :
    (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z ∣ P.q₁ s ∧
    span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} =
      differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ∧
    (𝓞 P.K)[z] = ⊤ :=
  ⟨eval_derivative_cyclotomic_dvd_q₁ hz, (differentIdeal_eq_span_derivative_cyclotomic hz).symm,
    adjoin_eq_top_of_isPrimitiveRoot hz⟩

/-! ### The generator P'(ζ) and the different of `E` -/

/-- The value at `ζ` of the derivative of the `q₁`-th cyclotomic polynomial, as an element of `𝓞 E`.
It generates the different of `E/K`. -/
abbrev relDifferentGen (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval (P.zetaInt s)

lemma relDifferentGen_dvd_q₁ : P.relDifferentGen s ∣ P.q₁ s :=
  eval_derivative_cyclotomic_dvd_q₁ isPrimitiveRoot_zetaInt

lemma differentIdeal_eq_span_relDifferentGen :
    differentIdeal (𝓞 P.K) (𝓞 (P.E s)) = span {P.relDifferentGen s} :=
  differentIdeal_eq_span_derivative_cyclotomic isPrimitiveRoot_zetaInt

@[simp↓]
lemma relDifferentGen_ne_zero (P : Parameters) (s : ℕ) : (relDifferentGen P s).val ≠ 0 :=
  coe_ne_zero_iff.2 (ne_zero_of_dvd_ne_zero (Nat.cast_ne_zero.2 (ne _)) relDifferentGen_dvd_q₁)

/-- The different of `E` over `ℚ` is generated by the product of the generator `relDifferentGen` of
the different of `E/K` and `√-d`. -/
lemma differentIdeal_eq_span_relDifferentGen_mul :
    differentIdeal ℤ (𝓞 (P.E s)) = span {P.relDifferentGen s * P.sqrtNegDInE s} := by
  -- transitivity of the different in `ℚ ⊆ K ⊆ E`
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.K),
    differentIdeal_eq_span_relDifferentGen, map_differentIdeal_eq_span_sqrtNegDInE,
    span_singleton_mul_span_singleton]

lemma conductor_mem_differentIdeal :
    ((P.q₁ s * P.d : ℕ) : 𝓞 (P.E s)) ∈ differentIdeal ℤ (𝓞 (P.E s)) := by
  rw [Nat.cast_mul, differentIdeal_eq_span_relDifferentGen_mul, mem_span_singleton]
  exact mul_dvd_mul relDifferentGen_dvd_q₁ sqrtNegDInE_dvd_d

/-! ### The imaginary generator -/

/-- The generator `relDifferentGen` of the different of `E/K` is the product of `ζ - a`, where
`ζ = zetaInt` is the chosen primitive `q₁`-th root of unity in `𝓞 E` and `a` runs over the other
primitive `q₁`-th roots of unity. -/
lemma relDifferentGen_eq_prod_sub [DecidableEq (𝓞 (P.E s))] :
    P.relDifferentGen s =
      ∏ a ∈ (primitiveRoots (P.q₁ s) (𝓞 (P.E s))).erase (P.zetaInt s), (P.zetaInt s - a) := by
  rw [relDifferentGen, cyclotomic_eq_prod_X_sub_primitiveRoots isPrimitiveRoot_zetaInt,
    ← mul_prod_erase _ _ ((mem_primitiveRoots (pos _)).2 isPrimitiveRoot_zetaInt)]
  simp [eval_prod]

/-- Let `ζ = P.zetaInt s` be the chosen primitive `q₁`-th root of unity in `𝓞 E`, `E = K(ζ)`. For
every primitive `q₁`-th root of unity `a` in `𝓞 E`, some `u` with `star u * u = 1` makes
`u * (ζ - a)` fixed by complex conjugation `star`. -/
lemma exists_unit_mul_zetaInt_sub_real {a : 𝓞 (P.E s)} (ha : IsPrimitiveRoot a (P.q₁ s)) :
    ∃ u : 𝓞 (P.E s), star u * u = 1 ∧ star (u * (P.zetaInt s - a)) = u * (P.zetaInt s - a) := by
  -- As `q₁` is even, `a = ζ ^ (2 * e + 1)`. With `i * i = -1`, take `u = i * star ζ ^ (e + 1)`:
  -- then `u * (ζ - a) = i * (star ζ ^ e - ζ ^ e)` is a product of two imaginary elements.
  obtain ⟨l, -, hl, rfl⟩ := isPrimitiveRoot_zetaInt.isPrimitiveRoot_iff.1 ha
  obtain ⟨e, rfl⟩ : Odd l :=
    (hl.of_dvd_right ((dvd_pow_self 2 s.succ_ne_zero).trans two_pow_dvd_q₁)).odd_of_right
  obtain ⟨i, hi_sq, hi_star⟩ : ∃ i : 𝓞 (P.E s), i * i = -1 ∧ star i = -i :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one
  set ξ : 𝓞 (P.E s) := P.zetaInt s
  have h_unit (n : ℕ) : star ξ ^ n * ξ ^ n = 1 := star_zetaInt_pow_mul_zetaInt_pow_eq_one n
  have h_factor : star ξ ^ (e + 1) * (ξ - ξ ^ (2 * e + 1)) = star ξ ^ e - ξ ^ e := by
    linear_combination star ξ ^ e * h_unit 1 - ξ ^ e * h_unit (e + 1)
  refine ⟨i * star ξ ^ (e + 1), ?_, ?_⟩
  · rw [star_mul', hi_star, star_pow, star_star]
    linear_combination -(star ξ ^ (e + 1) * ξ ^ (e + 1)) * hi_sq + h_unit (e + 1)
  · rw [mul_assoc, h_factor, star_mul', hi_star, star_sub, star_pow, star_pow, star_star]
    ring

/-- Some `c` in `𝓞 E` with `star c * c = 1` makes `c * relDifferentGen` fixed by complex
conjugation `star`; here `relDifferentGen` is the generator of the different of `E/K`. -/
lemma exists_unit_mul_relDifferentGen_real :
    ∃ c : 𝓞 (P.E s), star c * c = 1 ∧ star (c * P.relDifferentGen s) = c * P.relDifferentGen s := by
  classical
  -- `relDifferentGen` is the product of the `ζ - a`; multiply the units that make each factor real.
  set S : Finset (𝓞 (P.E s)) := (primitiveRoots (P.q₁ s) (𝓞 (P.E s))).erase (P.zetaInt s)
  have h_factor : ∀ a ∈ S, ∃ u : 𝓞 (P.E s), star u * u = 1 ∧
      star (u * (P.zetaInt s - a)) = u * (P.zetaInt s - a) := fun a ha ↦
    exists_unit_mul_zetaInt_sub_real (isPrimitiveRoot_of_mem_primitiveRoots (mem_of_mem_erase ha))
  choose! u hu hu_real using h_factor
  refine ⟨∏ a ∈ S, u a, ?_, ?_⟩
  · rw [star_prod, ← prod_mul_distrib, prod_eq_one hu]
  · rw [relDifferentGen_eq_prod_sub, ← prod_mul_distrib, star_prod, prod_congr rfl hu_real]

/-- A chosen `c` in `𝓞 E` with `star c * c = 1` such that `c * relDifferentGen` is fixed by
`star`; see `star_differentGenPhase_mul_self` and `star_differentGenPhase_mul_relDifferentGen`. -/
def differentGenPhase (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (exists_unit_mul_relDifferentGen_real (P := P) (s := s)).choose

lemma star_differentGenPhase_mul_self : star (P.differentGenPhase s) * P.differentGenPhase s = 1 :=
  exists_unit_mul_relDifferentGen_real.choose_spec.1

lemma isUnit_differentGenPhase : IsUnit (P.differentGenPhase s) :=
  .of_mul_eq_one_right _ star_differentGenPhase_mul_self

/-- The element `c * relDifferentGen * √-d` of `𝓞 E`, where `c = differentGenPhase`; the comments
write `ϖ` for it. It is a purely imaginary generator of the different of `E`: see `star_deltaE` and
`differentIdeal_eq_span_deltaE`. -/
def deltaE (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  P.differentGenPhase s * (P.relDifferentGen s * P.sqrtNegDInE s)

lemma deltaE_def : P.deltaE s = P.differentGenPhase s * (P.relDifferentGen s * P.sqrtNegDInE s) :=
  rfl

lemma differentIdeal_eq_span_deltaE : differentIdeal ℤ (𝓞 (P.E s)) = span {P.deltaE s} := by
  rw [deltaE_def, span_singleton_mul_left_unit isUnit_differentGenPhase,
    differentIdeal_eq_span_relDifferentGen_mul]

/-- The product of `v (P.deltaE s)` over all infinite places `v` of `E` (the type `P.Φ s`) is the
root discriminant of `E` raised to the number of infinite places. -/
lemma prod_deltaE_eq_rootDiscr_pow :
    ∏ v : P.Φ s, v (P.deltaE s).val = rootDiscr (P.E s) ^ Core.numInfPlaces (P.E s) := by
  -- The square of the product is `|N (P.deltaE s)|`, the norm of the different, that is
  -- `|discr E|`.
  have h_absNorm : absNorm (span {P.deltaE s}) = (discr (P.E s)).natAbs := by
    rw [← differentIdeal_eq_span_deltaE, absNorm_differentIdeal (P.E s)]
  rw [← sq_eq_sq₀ (prod_nonneg fun v _ ↦ apply_nonneg v _) (pow_pos (rootDiscr_pos _) _).le]
  calc (∏ v : P.Φ s, v (P.deltaE s).val) ^ 2 = |(norm ℚ (P.deltaE s).val : ℝ)| := by
        simpa [prod_pow] using prod_eq_abs_norm (P.deltaE s).val
    _ = |(discr (P.E s) : ℝ)| := by
        simpa [← coe_norm_int] using congrArg (Nat.cast : ℕ → ℝ) h_absNorm
    _ = (rootDiscr (P.E s) ^ Core.numInfPlaces (P.E s)) ^ 2 := by rw [abs_discr_eq_rootDiscr_pow]

/-- The element `c = differentGenPhase`, which satisfies `star c * c = 1`, has absolute value `1`
under the chosen embedding `Φ v : E →+* ℂ` at every infinite place `v`. -/
lemma norm_Φ_differentGenPhase (v : P.Φ s) : ‖Φ v (P.differentGenPhase s).val‖ = 1 := by
  have h_sq : ‖Φ v (P.differentGenPhase s).val‖ ^ 2 = 1 := by
    simpa [sq] using congrArg (fun x : 𝓞 (P.E s) ↦ ‖Φ v x.val‖) star_differentGenPhase_mul_self
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h_sq

/-- At every infinite place `v` of `E = P.E s`, `|deltaE|_v = |relDifferentGen|_v * √d`. Here
`deltaE` generates the different of `E/ℚ` and `relDifferentGen` the different of `E/K`. -/
lemma infinitePlace_apply_deltaE (v : P.Φ s) :
    v (P.deltaE s).val = v (P.relDifferentGen s).val * √P.d := by
  -- `deltaE = differentGenPhase * relDifferentGen * √-d`; read `v` through `Φ v : E →+* ℂ`
  have apply_eq_norm (x : P.E s) : v x = ‖Φ v x‖ := by rw [← apply, mk_Φ]
  have h_sqrt : ‖Φ v (P.sqrtNegDInE s).val‖ = √P.d := by simp
  simp only [apply_eq_norm, deltaE_def, map_mul, norm_mul, norm_Φ_differentGenPhase, h_sqrt,
    one_mul]

end Different

/-!
## Decomposition of rational primes in E

* `New.Parameters.intValuation_natCast_eq_exp_neg_one`: a prime not dividing `q₁ d` is unramified.
* `New.Parameters.smul_eq_self_iff_of_inert`, `New.Parameters.smul_eq_star_iff_of_inert`,
  `New.Parameters.q_eq_pow_lcm_of_inert`: the case `(p/d) = -1`, where `(p/d)` is `New.chiK d p`.
* `New.Parameters.natCast_dvd_pow_sub_galOfPlaceInt_star`: in that case, for odd `n`, the `pⁿ`-th
  power is modulo `p` complex conjugation followed by the Galois element named by `-pⁿ`.
-/

section Decomposition

open _root_.NumberField _root_.IsDedekindDomain _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.FiniteField _root_.Algebra _root_.Ideal.Algebra _root_.CharP _root_.ZMod _root_.NeZero _root_.GRHReadable.New.QuadField _root_.Polynomial

attribute [local instance] Quotient.field ZMod.algebra

variable {P : Parameters} {s p : ℕ}

/-! ### The action on finite places and the Frobenius element -/

/-- The ring endomorphism of `𝓞 E` given by the element `σ_v = galOfPlace s v` of `Gal(E/K)`
attached to the infinite place `v`. -/
def galOfPlaceInt (v : P.Φ s) : 𝓞 (P.E s) →+* 𝓞 (P.E s) :=
  MulSemiringAction.toRingHom Gal(P.E s/P.K) (𝓞 (P.E s)) (P.galOfPlace s v)

@[simp]
theorem coe_galOfPlaceInt {v : P.Φ s} (x : 𝓞 (P.E s)) :
    (galOfPlaceInt v x : P.E s) = P.galOfPlace s v x := rfl

/-- An infinite place `v` acts on the finite places of `E` by pullback along the element
`galOfPlace s v` of `Gal(E/K)`. -/
instance instSMulΦFinPlaceE : SMul (P.Φ s) (FinPlace (P.E s)) := ⟨(FinPlace.comap <| P.galOfPlace s ·)⟩

/-- An integer `x` of `E` lies in the prime `v • w` if and only if `σ_v x` lies in `w`, where `σ_v`
is the element of `Gal(E/K)` attached to `v`. -/
@[simp]
lemma mem_asIdeal_smul_iff {v : P.Φ s} {w : FinPlace (P.E s)} {x : 𝓞 (P.E s)} :
    x ∈ (v • w).asIdeal ↔ galOfPlaceInt v x ∈ w.asIdeal := .rfl

/-- The Frobenius element at the prime `p`: the pair of the place named by the integer `(p/d) p`
and the sign `(p/d) = chiK P.d p`. Let `p ∤ q₁ d` be prime and `e = ±1`. Then `(v, e)` is its
`n`-th power exactly when, modulo a prime above `p`, `galOfPlaceInt v` acts as the `n`-th power of
Frobenius, composed with complex conjugation if `e = -1`
(`New.Parameters.map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow`). -/
@[simp]
def frobElem (s p : ℕ) : P.Φ s × ℤ := (P.placeOfInt s (chiK P.d p * p), chiK P.d p)

/-- The pair `(c, e)` is the identity of `𝓞 E` with the sign `1`, or complex conjugation with the
sign `-1`. -/
def IsIdOrConjWithSign (c : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)) (e : ℤ) : Prop :=
  c = RingEquiv.refl (𝓞 (P.E s)) ∧ e = 1 ∨ c = starRingAut ∧ e = -1

lemma isIdOrConjWithSign_refl : IsIdOrConjWithSign (RingEquiv.refl (𝓞 (P.E s))) 1 := .inl ⟨rfl, rfl⟩

lemma isIdOrConjWithSign_star : IsIdOrConjWithSign (starRingAut : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)) (-1) :=
  .inr ⟨rfl, rfl⟩

lemma IsIdOrConjWithSign.sign_eq_one_or_neg_one {c : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)} {e : ℤ}
    (h_sign : IsIdOrConjWithSign c e) : e = 1 ∨ e = -1 :=
  h_sign.imp And.right And.right

/-- Two ring maps `f g` from `𝓞 E` to a commutative ring `R` are equal if they agree at `zetaInt`
(the chosen primitive `q₁`-th root of unity `ζ`) and at `betaKInE = (1 + √-d) / 2`. -/
lemma ringHom_ext_zetaInt_betaKInE {R : Type*} [CommRing R] {f g : 𝓞 (P.E s) →+* R}
    (h_zeta : f (P.zetaInt s) = g (P.zetaInt s)) (h_beta : f (P.betaKInE s) = g (P.betaKInE s)) :
    f = g := by
  -- `𝓞 E = ℤ[betaKInE, zetaInt]`
  refine RingHom.toIntAlgHom_injective (AlgHom.ext_of_adjoin_eq_top adjoin_betaKInE_zetaInt_eq_top
    ?_)
  rintro x (rfl | rfl)
  exacts [h_beta, h_zeta]

lemma ne_two_of_not_dvd_q₁ (hp_not_dvd : ¬p ∣ P.q₁ s) : p ≠ 2 := by
  rintro rfl
  exact hp_not_dvd ((dvd_pow_self 2 s.succ_ne_zero).trans two_pow_dvd_q₁)

variable [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
  {v : P.Φ s} {w w' : FinPlace (P.E s)} {c : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)} {e : ℤ}

lemma isCoprime_q₀_of_not_dvd (hp_not_dvd : ¬p ∣ P.q₁ s) : IsCoprime (p : ℤ) P.q₀ :=
  Nat.isCoprime_iff_coprime.2 <| hp.out.coprime_iff_not_dvd.2 fun h_dvd ↦
    hp_not_dvd (h_dvd.mul_right (towerDeg s))

/-- Let `E = P.E s`, `p ∤ q₁ = P.q₁ s` be prime, and `φ : 𝓞 E → R` a ring map to characteristic `p`.
Let `(c, e)` be the identity with sign `1` or complex conjugation with sign `-1`. Write
`σ v = galOfPlaceInt v` for the Galois element of the infinite place `v`. Then
`φ (σ v x) = φ (c x) ^ pⁿ` for all `x` exactly when two conditions on the generators hold. First,
`φ (σ v ζ) = φ (σ u ζ)` for `ζ = zetaInt`, with `u = placeOfInt (e pⁿ)` the place of the class of
`e pⁿ` in `(ℤ/q₁)ˣ`. Second, `(p/d)ⁿ e φ(√-d) = φ(√-d)`, with `√-d = P.sqrtNegDInE s`, `d = P.d` and
`(p/d) = chiK P.d p` the Legendre symbol. -/
lemma forall_map_galOfPlaceInt_eq_pow_iff (hp_not_dvd : ¬p ∣ P.q₁ s) (φ : 𝓞 (P.E s) →+* R) (n : ℕ)
    (h_sign : IsIdOrConjWithSign c e) :
    (∀ x : 𝓞 (P.E s), φ (galOfPlaceInt v x) = φ (c x) ^ p ^ n) ↔
      φ (galOfPlaceInt v (P.zetaInt s)) =
          φ (galOfPlaceInt (P.placeOfInt s (e * p ^ n)) (P.zetaInt s)) ∧
        chiK P.d p ^ n * e * φ (P.sqrtNegDInE s) = φ (P.sqrtNegDInE s) := by
  -- Both sides of the equation are ring maps in `x`, and `𝓞 E = ℤ[betaKInE, zetaInt]`; so compare
  -- them at the two generators.
  have on_generators : (∀ x : 𝓞 (P.E s), φ (galOfPlaceInt v x) = φ (c x) ^ p ^ n) ↔
      φ (galOfPlaceInt v (P.zetaInt s)) = φ (c (P.zetaInt s)) ^ p ^ n ∧
        φ (galOfPlaceInt v (P.betaKInE s)) = φ (c (P.betaKInE s)) ^ p ^ n := by
    refine ⟨fun h_all ↦ ⟨h_all _, h_all _⟩, fun ⟨h_zeta, h_beta⟩ ↦ ?_⟩
    exact DFunLike.congr_fun (ringHom_ext_zetaInt_betaKInE (f := φ.comp (galOfPlaceInt v))
      (g := (iterateFrobenius R p n).comp (φ.comp c.toRingHom)) h_zeta h_beta)
  -- At `zetaInt`: conjugation inverts it, so both sides are `ζ ^ (e * p ^ n)`.
  have at_zeta : c (P.zetaInt s) ^ p ^ n =
      galOfPlaceInt (P.placeOfInt s (e * p ^ n)) (P.zetaInt s) := by
    have h_coprime : IsCoprime ((p : ℤ) ^ n) P.q₀ := (isCoprime_q₀_of_not_dvd hp_not_dvd).pow_left
    rcases h_sign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [RingOfIntegers.ext_iff, ← zpow_natCast,
      galOfPlace_placeOfInt_zeta h_coprime, galOfPlace_placeOfInt_zeta h_coprime.neg_left]
  -- At `betaKInE`: Frobenius multiplies `√-d = 2 * betaKInE - 1` by `chiK P.d p`.
  have at_beta : φ (galOfPlaceInt v (P.betaKInE s)) = φ (c (P.betaKInE s)) ^ p ^ n ↔
      2 * φ (galOfPlaceInt v (P.betaKInE s)) - 1 = chiK P.d p ^ n * φ (c (P.sqrtNegDInE s)) :=
    eq_map_betaK_pow_iff (ne_two_of_not_dvd_q₁ hp_not_dvd)
      (φ.comp (c.toRingHom.comp (algebraMap (𝓞 P.K) (𝓞 (P.E s))))) n _
  -- `galOfPlaceInt v` fixes `betaKInE`, and `c` multiplies `√-d` by `e`.
  have gal_beta : 2 * φ (galOfPlaceInt v (P.betaKInE s)) - 1 = φ (P.sqrtNegDInE s) := by
    simp [galOfPlaceInt, sqrtNegDInE, map_ofNat]
  have c_sqrt : c (P.sqrtNegDInE s) = e * P.sqrtNegDInE s := by
    rcases h_sign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [star_sqrtNegDInE]
  rw [on_generators, ← map_pow, at_zeta, at_beta, gal_beta, c_sqrt, map_mul, map_intCast, mul_assoc,
    eq_comm (a := φ (P.sqrtNegDInE s))]

/-- For a prime `p ∤ d`, every power of the Legendre symbol `(p/d)` is `1` or `-1`. -/
lemma chiK_pow_eq_one_or_neg_one (hp_not_dvd : ¬p ∣ P.d) (n : ℕ) :
    chiK P.d p ^ n = 1 ∨ chiK P.d p ^ n = -1 := by
  rcases chiK_cases P.d p with ⟨h_eq, -⟩ | ⟨-, h_chi | h_chi⟩
  · exact absurd h_eq.dvd hp_not_dvd
  · simp [h_chi]
  · simpa [h_chi] using neg_one_pow_eq_or ℤ n

omit [Fact p.Prime] in
/-- Let `φ : 𝓞 E → R` be a ring map to a domain whose characteristic `p` does not divide `q₁`.
For infinite places `u v : P.Φ s`, write `σ v = galOfPlaceInt v` for the Galois element of `E/K`
attached to `v`, a ring endomorphism of `𝓞 E`. Let `ζ = zetaInt` be the chosen primitive `q₁`-th
root of unity in `𝓞 E`. Then `φ (σ v ζ) = φ (σ u ζ)` if and only if `v = u`. -/
lemma map_galOfPlaceInt_zetaInt_inj [IsDomain R] (φ : 𝓞 (P.E s) →+* R) (hp_not_dvd : ¬p ∣ P.q₁ s)
    (u : P.Φ s) :
    φ (galOfPlaceInt v (P.zetaInt s)) = φ (galOfPlaceInt u (P.zetaInt s)) ↔ v = u := by
  -- `φ zetaInt` is still a primitive `q₁`-th root of unity
  have : NeZero (P.q₁ s : R) := of_not_dvd R hp_not_dvd
  have primitive : IsPrimitiveRoot (φ (P.zetaInt s)) (P.q₁ s) := isRoot_cyclotomic_iff.1 <| by
    simpa using (isPrimitiveRoot_zetaInt.isRoot_cyclotomic one_le).map (f := φ)
  -- `σ_t` raises `ζ` to the residue modulo `q₁` that names `t`
  let residue (t : P.Φ s) : ZMod (P.q₁ s) := P.placeMulEquiv s t
  have gal_zeta (t : P.Φ s) : galOfPlaceInt t (P.zetaInt s) = P.zetaInt s ^ (residue t).val :=
    RingOfIntegers.ext (galOfPlace_zeta t)
  rw [gal_zeta, gal_zeta, map_pow, map_pow]
  refine ⟨fun h_eq ↦ ?_, fun h_eq ↦ by rw [h_eq]⟩
  simpa [residue, Units.val_inj] using
    val_injective _ (primitive.pow_inj (val_lt _) (val_lt _) h_eq)

/-- Let `p ∤ q₁ d` be prime, `φ : 𝓞 E → R` a ring map to a domain of characteristic `p`, and `c`
the identity or complex conjugation, with sign `e`. Write `σ v = galOfPlaceInt v` for the Galois
element of the infinite place `v`. Then `φ (σ v x) = φ (c x) ^ pⁿ` for all `x` exactly when
`(v, e)` is the `n`-th power of the Frobenius element at `p`, the pair of the place of the class of
`(p/d) p` in `(ℤ/q₁)ˣ` and the Legendre symbol `(p/d)`. -/
lemma map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow [IsDomain R] (φ : 𝓞 (P.E s) →+* R) (n : ℕ)
    (h_sign : IsIdOrConjWithSign c e) (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    (∀ x : 𝓞 (P.E s), φ (galOfPlaceInt v x) = φ (c x) ^ p ^ n) ↔
      (v, e) = P.frobElem s p ^ n := by
  -- The first condition of `forall_map_galOfPlaceInt_eq_pow_iff` determines `v`; as
  -- `φ sqrtNegDInE ≠ 0`, the second one determines `e`.
  obtain ⟨hp_not_dvd_q₁, hp_not_dvd_d⟩ : ¬p ∣ P.q₁ s ∧ ¬p ∣ P.d := by
    rwa [hp.out.dvd_mul, not_or] at hp_not_dvd
  have sqrt_sq : φ (P.sqrtNegDInE s) ^ 2 = -P.d :=
    map_sqrtNegDInt_sq (φ.comp (algebraMap (𝓞 P.K) (𝓞 (P.E s))))
  have sqrt_ne_zero : φ (P.sqrtNegDInE s) ≠ 0 := fun h_zero ↦ by
    simp [h_zero, CharP.cast_eq_zero_iff R p, hp_not_dvd_d] at sqrt_sq
  -- `chiK P.d p ^ n` and `e` are `1` or `-1`, which stay distinct in `R` because `p ≠ 2`
  have neg_one_ne_one : (-1 : R) ≠ 1 := by
    simpa [_root_.neg_one_eq_one_iff, ringChar.eq R p] using ne_two_of_not_dvd_q₁ hp_not_dvd_q₁
  have sign_iff : chiK P.d p ^ n * e * φ (P.sqrtNegDInE s) = φ (P.sqrtNegDInE s) ↔
      e = chiK P.d p ^ n := by
    rw [mul_left_eq_self₀, or_iff_left sqrt_ne_zero, ← Int.cast_pow]
    rcases chiK_pow_eq_one_or_neg_one hp_not_dvd_d n with h_pow | h_pow <;>
      rcases h_sign.sign_eq_one_or_neg_one with rfl | rfl <;> simp [h_pow, neg_one_ne_one]
  have frobElem_pow : P.frobElem s p ^ n =
      (P.placeOfInt s (chiK P.d p ^ n * p ^ n), chiK P.d p ^ n) := by simp [placeOfInt_pow, mul_pow]
  rw [forall_map_galOfPlaceInt_eq_pow_iff hp_not_dvd_q₁ φ n h_sign,
    map_galOfPlaceInt_zetaInt_inj φ hp_not_dvd_q₁, sign_iff, frobElem_pow, Prod.mk.injEq]
  exact and_congr_left fun he : e = chiK P.d p ^ n ↦ by rw [he]

/-! ### Decomposition groups, norms and ramification -/

/-- Let `v : P.Φ s` be an infinite place of `E`, and write `σ v = galOfPlaceInt v` for its Galois
element of `E/K`, a ring endomorphism of `𝓞 E`. Let `w` be a place above the prime `p`, and let `c`
be any ring automorphism of `𝓞 E`. If `v • w` is also the pullback of `w` along `c`, then for some
`n : ℕ`, `σ v x ≡ (c x) ^ (p ^ n)` modulo `w` for all `x ∈ 𝓞 E`. -/
lemma exists_mk_galOfPlaceInt_eq_pow_of_smul_eq (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (h_smul : v • w = HeightOneSpectrum.comap c c.surjective w) :
    ∃ n : ℕ, ∀ x : 𝓞 (P.E s), Ideal.Quotient.mk w.asIdeal (galOfPlaceInt v x) =
      Ideal.Quotient.mk w.asIdeal (c x) ^ p ^ n := by
  -- `galOfPlaceInt v ∘ c⁻¹` induces an endomorphism of the residue field, a power of Frobenius.
  have : CharP (𝓞 (P.E s) ⧸ w.asIdeal) p := w.charP_quotient hp_mem
  have h_mem (x : 𝓞 (P.E s)) : galOfPlaceInt v x ∈ w.asIdeal ↔ c x ∈ w.asIdeal := by
    rw [← mem_asIdeal_smul_iff, h_smul]
    rfl
  have le_comap : w.asIdeal ≤ w.asIdeal.comap ((galOfPlaceInt v).comp c.symm) :=
    fun x hx ↦ (h_mem (c.symm x)).2 (by simpa using hx)
  let induced : (𝓞 (P.E s) ⧸ w.asIdeal) →ₐ[ZMod p] 𝓞 (P.E s) ⧸ w.asIdeal :=
    .mk' (quotientMap _ _ le_comap) (ZMod.map_smul _)
  obtain ⟨⟨n, -⟩, hn : frobeniusAlgHom (ZMod p) (𝓞 (P.E s) ⧸ w.asIdeal) ^ n = induced⟩ :=
    (bijective_frobeniusAlgHom_pow (ZMod p) _).surjective induced
  exact ⟨n, fun x ↦ by simpa [induced, coe_frobeniusAlgHom] using
    (DFunLike.congr_fun hn (Ideal.Quotient.mk w.asIdeal (c x))).symm⟩

/-- The decomposition group is generated by the Frobenius element. Let `p ∤ q₁ d` be prime, `w` a
finite place of `E = K(ζ)` above `p`, and `c` the identity (sign `e = 1`) or complex conjugation
(sign `e = -1`). The Frobenius element `P.frobElem s p` is the pair of the place of the class of
`(p/d) p` in `(ℤ/q₁)ˣ` and the Legendre symbol `(p/d) = chiK P.d p`. Then `v • w`, the pullback of
`w` along the Galois element of the infinite place `v`, is the pullback of `w` along `c` exactly
when `(v, e)` is a power of this pair. -/
lemma smul_eq_iff_exists_frobElem_pow (h_sign : IsIdOrConjWithSign c e)
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    v • w = HeightOneSpectrum.comap c c.surjective w ↔ ∃ n : ℕ, (v, e) = P.frobElem s p ^ n := by
  have : CharP (𝓞 (P.E s) ⧸ w.asIdeal) p := w.charP_quotient hp_mem
  let π : 𝓞 (P.E s) →+* 𝓞 (P.E s) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  have frob_iff (n : ℕ) : (v, e) = P.frobElem s p ^ n ↔
      ∀ x : 𝓞 (P.E s), π (galOfPlaceInt v x) = π (c x) ^ p ^ n :=
    (map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow π n h_sign hp_not_dvd).symm
  simp only [frob_iff]
  refine ⟨exists_mk_galOfPlaceInt_eq_pow_of_smul_eq hp_mem, fun ⟨n, h_frob⟩ ↦ ?_⟩
  -- modulo `w`, `galOfPlaceInt v x` is a power of `c x`, so the two vanish together
  ext x
  change galOfPlaceInt v x ∈ w.asIdeal ↔ c x ∈ w.asIdeal
  rw [← eq_zero_iff_mem, ← eq_zero_iff_mem, h_frob, pow_eq_zero_iff (pow_ne_zero n hp.out.ne_zero)]

/-- Let `p ∤ q₁ d` be prime and `w` a place above `p`. Then `v`, read in `Gal(E/K) = (ℤ/q₁)ˣ`, fixes
`w` exactly when `(v, 1)` is a power of the Frobenius element `((p/d) p, (p/d))` at `p`. -/
lemma smul_eq_self_iff_exists_frobElem_pow (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    v • w = w ↔ ∃ n : ℕ, (v, (1 : ℤ)) = P.frobElem s p ^ n :=
  smul_eq_iff_exists_frobElem_pow isIdOrConjWithSign_refl hp_mem hp_not_dvd

/-- Let `p ∤ q₁ d` be prime and `w` a place above `p`. Then `v`, read in `Gal(E/K) = (ℤ/q₁)ˣ`, sends
`w` to `w̄` exactly when `(v, -1)` is a power of the Frobenius element `((p/d) p, (p/d))` at `p`. -/
lemma smul_eq_star_iff_exists_frobElem_pow (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    v • w = star w ↔ ∃ n : ℕ, (v, (-1 : ℤ)) = P.frobElem s p ^ n :=
  smul_eq_iff_exists_frobElem_pow isIdOrConjWithSign_star hp_mem hp_not_dvd

/-- Let `p ∤ q₁ d` be prime and `w` a place of `E` above `p`. Then the norm `w.q` of `w` is `p ^ m`,
where `m` is the order of the Frobenius element `frobElem s p` at `p`. -/
lemma q_eq_pow_orderOf_frobElem (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    w.q = p ^ orderOf (P.frobElem s p) := by
  -- The order and the residue degree `f` have the same multiples `n`: those with
  -- `x ^ p ^ n ≡ x` modulo `w` for all `x`.
  have : CharP (𝓞 (P.E s) ⧸ w.asIdeal) p := w.charP_quotient hp_mem
  let π : 𝓞 (P.E s) →+* 𝓞 (P.E s) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  obtain ⟨f, hq, hf⟩ : ∃ f, w.q = p ^ f ∧ ∀ n : ℕ, f ∣ n ↔ ∀ x : 𝓞 (P.E s), π x ^ p ^ n = π x :=
    w.exists_q_eq_pow hp_mem
  have frob_iff (n : ℕ) : (∀ x : 𝓞 (P.E s), π x ^ p ^ n = π x) ↔ P.frobElem s p ^ n = 1 := by
    simpa [galOfPlaceInt, eq_comm, Prod.ext_iff] using
      map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow (v := 1) π n isIdOrConjWithSign_refl hp_not_dvd
  have order_eq : orderOf (P.frobElem s p) = f :=
    Nat.dvd_right_iff_eq.1 fun n ↦ by rw [orderOf_dvd_iff_pow_eq_one, hf, frob_iff]
  rw [hq, order_eq]

/-- Let `p ∤ q₁ d` be prime and `w` a place above `p`. Then `p` does not lie in the square of the
prime ideal `w`. -/
lemma natCast_notMem_sq (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    (p : 𝓞 (P.E s)) ∉ w.asIdeal ^ 2 := by
  -- otherwise `w ^ 2 ∋ p` makes `w` divide the different, which contains `q₁ * d`
  refine fun h_sq ↦ hp_not_dvd ((w.natCast_mem_iff_dvd hp_mem).1 ?_)
  exact le_of_dvd (dvd_differentIdeal_of_mem_sq h_sq) conductor_mem_differentIdeal

/-- Let `p ∤ q₁ d` be prime and `w` a finite place of `E` above `p`. Then `p` has order exactly `1`
at `w` (multiplicative valuation `exp (-1)`); so `p` is unramified at `w`. -/
lemma intValuation_natCast_eq_exp_neg_one (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    w.intValuation p = WithZero.exp (-1) := by
  have mult : multiplicity w.asIdeal (span {(p : 𝓞 (P.E s))}) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by simpa using hp_mem)
      (by simpa using natCast_notMem_sq hp_mem hp_not_dvd)
  simp [intValuation_eq_exp_neg_multiplicity, ne, mult]

open scoped _root_.Pointwise in
/-- The group `Gal(E/ℚ)` acts transitively on the finite places of `E` above a prime `p`. -/
lemma exists_gal_smul_mem_iff (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hw' : (p : 𝓞 (P.E s)) ∈ w'.asIdeal) :
    ∃ σ : Gal(P.E s/ℚ), ∀ x : 𝓞 (P.E s), σ • x ∈ w.asIdeal ↔ x ∈ w'.asIdeal := by
  have under_eq : w'.asIdeal.under ℤ = w.asIdeal.under ℤ := by
    ext n
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg <;>
      simp [w.natCast_mem_iff_dvd hw, w'.natCast_mem_iff_dvd hw']
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(P.E s/ℚ), w.asIdeal = σ • w'.asIdeal :=
    IsInvariant.exists_smul_of_under_eq ℤ _ Gal(P.E s/ℚ) w'.asIdeal w.asIdeal under_eq
  exact ⟨σ, fun x ↦ by simp [hσ]⟩

/-- Let `w` and `w'` be finite places of `E` above the prime `p`. Then `w'` is `v • w` or its
conjugate for some infinite place `v`, read as an element of `Gal(E/K)`. -/
lemma exists_smul_eq_or_star (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hw' : (p : 𝓞 (P.E s)) ∈ w'.asIdeal) :
    ∃ v : P.Φ s, v • w = w' ∨ star (v • w) = w' := by
  -- Some `σ` in `Gal(E/ℚ)` moves `w'` to `w`. The chosen embedding `Φ u : E →+* ℂ` at a place `u`
  -- is `Φ 1 ∘ galOfPlace u` (`phi_mul`). For the place `v` of `φ = Φ 1 ∘ σ`, `Φ v` is `φ` or its
  -- conjugate (`Φ_mk_eq_or_star_eq`), so `galOfPlace v` is `σ` or `σ` composed with conjugation.
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(P.E s/ℚ), ∀ x : 𝓞 (P.E s), σ • x ∈ w.asIdeal ↔ x ∈ w'.asIdeal :=
    exists_gal_smul_mem_iff hw hw'
  let φ : P.E s →+* ℂ := (Φ 1).comp σ.toRingHom
  let v : P.Φ s := .mk φ
  have φ_apply (x : 𝓞 (P.E s)) : φ x = Φ 1 ((σ • x : 𝓞 (P.E s)) : P.E s) := rfl
  have Φ_apply (x : 𝓞 (P.E s)) : Φ v (x : P.E s) = Φ 1 (galOfPlaceInt v x : P.E s) := by
    rw [coe_galOfPlaceInt, ← phi_mul, one_mul]
  refine ⟨v, (Φ_mk_eq_or_star_eq φ).imp (fun hφ : Φ v = φ ↦ ?_) (fun hφ : star (Φ v) = φ ↦ ?_)⟩
  · have gal_eq (x : 𝓞 (P.E s)) : galOfPlaceInt v x = σ • x :=
      RingOfIntegers.ext ((Φ 1).injective (by rw [← Φ_apply, ← φ_apply, hφ]))
    ext x
    rw [mem_asIdeal_smul_iff, gal_eq, hσ]
  · have gal_eq (x : 𝓞 (P.E s)) : galOfPlaceInt v (star x) = σ • x := by
      refine RingOfIntegers.ext ((Φ 1).injective ?_)
      rw [← Φ_apply, ← φ_apply, ← hφ]
      simp
    ext x
    rw [mem_star_place, mem_asIdeal_smul_iff, gal_eq, hσ]

/-! ### Inert primes and self-conjugate places -/

/-- A prime `p` with Legendre symbol `(p/d) = -1` does not divide `q₁ d`. -/
@[local simp]
lemma not_dvd_q₁_mul_d_of_inert (h_inert : chiK P.d p = -1) : ¬p ∣ P.q₁ s * P.d := by
  -- primes that divide `q₁` have character `1`, and `d` has character `0`
  refine hp.out.not_dvd_mul (fun hp_dvd_q₁ ↦ ?_) (fun hp_dvd_d ↦ ?_)
  · simp [P.chiK_eq_one_of_dvd hp.out hp_dvd_q₁] at h_inert
  · obtain rfl : p = P.d := (Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).1 hp_dvd_d
    simp [natCast_self, MulChar.map_zero] at h_inert

/-! ### Primes congruent to `1` modulo `q₁ d` -/

omit [Fact p.Prime] in
lemma chiK_eq_one_of_modEq_one (hp_modEq : p ≡ 1 [MOD P.q₁ s * P.d]) : chiK P.d p = 1 := by
  simp [(natCast_eq_natCast_iff p 1 P.d).2 hp_modEq.of_mul_left]

/-- A prime `p ≡ 1` modulo `q₁ d` does not divide `q₁ d`. -/
@[local simp]
lemma not_dvd_q₁_mul_d_of_modEq_one (hp_modEq : p ≡ 1 [MOD P.q₁ s * P.d]) :
    ¬p ∣ P.q₁ s * P.d := fun h_dvd ↦ hp.out.not_dvd_one ((hp_modEq.dvd_iff h_dvd).1 dvd_rfl)

omit [Fact p.Prime] in
lemma frobElem_eq_one (hp_modEq : p ≡ 1 [MOD P.q₁ s * P.d]) : P.frobElem s p = 1 := by
  simp [placeOfInt, chiK_eq_one_of_modEq_one hp_modEq,
    (natCast_eq_natCast_iff p 1 (P.q₁ s)).2 hp_modEq.of_mul_right]

/-- If `w` is a finite place of `E` above a prime `p ≡ 1` modulo `q₁ d`, then no infinite place `v`
of `E`, read as an element of `Gal(E/K)`, sends `w` to its complex conjugate `star w`. -/
lemma smul_ne_star (hp_modEq : p ≡ 1 [MOD P.q₁ s * P.d]) (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    v • w ≠ star w := by
  -- the Frobenius element is trivial, so `(v, -1)` is not a power of it
  rw [Ne, smul_eq_star_iff_exists_frobElem_pow hp_mem (not_dvd_q₁_mul_d_of_modEq_one hp_modEq),
    frobElem_eq_one hp_modEq]
  simp

end Decomposition

end New.Parameters

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.Edges
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Edges, halfway lattices and duality

An edge is a pair of lattices `L' ⊆ L` with `p L ⊆ L'` and `L / L'` of dimension `r` over the
residue field; `L'` is its origin. Let `w ^ 2 = p`, and consider forms of degree `n` in each of `N`
letters, with `k` variables in each letter. In a basis of `L'` adapted to the edge, the forms that
are integral for the lattice `L' + w L`, times `w ^ (-n N / 2)`, have as basis the normalized
monomials `w ^ (-depth β) z ^ β`, where the depth is the degree in the deep variables
(`New.FrobeniusCycle.deepIndicator`). This module of forms is the halfway lattice of the edge. The
file works with coefficient vectors in the normalized monomials, so the halfway lattice is the
module of all vectors.

* `New.monomialLattice`, `New.dividedPowerLattice`: the spans `H ⊇ H°` of the monomials `z ^ β` and
  of the `(n! ^ N / β!) z ^ β`; both are stable under `GL_k(W)`.
* `New.FrobeniusCycle.allEdgesForms`: the forms that lie in the halfway lattices of all edges from
  `L'`.
* `New.FrobeniusCycle.IsEdgePairing`: weights of a pairing for which `ρ(g)` and `ρ(gᵀ)` are adjoint;
  it pairs the halfway lattices of an edge and its dual.
* `New.FrobeniusCycle.edgeRestriction`, `New.FrobeniusCycle.originFunctions`: functions on origins
  as functions on edges, and the functions on edges that depend only on the origin.
* `New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd`,
  `New.FrobeniusCycle.mulVec_mulVec_eq_self_of_mem_originFunctions`: if every edge occurs, these
  functions form a direct summand, in which the integral functions on origins have small colength.
* `New.FrobeniusCycle.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms`,
  `New.FrobeniusCycle.IsEdgePairing.pow_dvd_pairing_letterRep`: vectors in `allEdgesForms` have
  coefficients divisible by a power of `w` at monomials of large defect, and pair with these
  monomials to multiples of a power of `w`.

Notions from other files:
* `New.FrobeniusCycle`: a prime `p`, ring maps from `W` to `O` indexed by the letters `s ∈ ℤ/N`,
  which are alternately even and odd, and an element `w` of `O` with `w ^ 2 = p`.
* `New.FrobeniusCycle.letterRep`: the matrix `ρ(g)` of `g ∈ GL_k(W)` on coefficient vectors. It
  substitutes the image of `g` in even letters and of its inverse transpose in odd letters;
  `ρ(g) h` is the translate of `h` by `g`.
* `New.twoBlock`: the blocks of sizes `r` and `k - r`; `New.parahoric`, `New.levi`: the stabilizer
  of the edge and the block diagonal subgroup.
* `New.FrobeniusCycle.translatesIn`: vectors whose translates by a Levi subgroup have coefficients
  in an ideal at a set of monomials. Two cases are `New.FrobeniusCycle.deepForms` (no translate has
  a monomial of depth below a bound) and `New.FrobeniusCycle.defectConditions`.
* `New.FrobeniusCycle.defectWeight`: real weights on the two variables of a root in each letter; the
  defect of a monomial is its weighted degree, and `defectConditions` is the condition on block
  diagonal translates at the monomials of large defect.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

noncomputable section

namespace New

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing _root_.Function _root_.Module _root_.Matrix.Module _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Ideal _root_.Ideal

/-- The left cosets of the parahoric subgroup with blocks of sizes `r` and `k - r`. For `r ≤ k` they
index the edges into the lattice `W ^ k`, that is, the sublattices that contain `𝔪 W ^ k`, for the
maximal ideal `𝔪` of `W`, and have a quotient of dimension `r` over the residue field: the
parahoric subgroup is the stabilizer of one of them. As matrices act transposed, the same cosets
index the edges from a lattice, which is how they are used here. -/
abbrev ParahoricCosets (W : Type) [CommRing W] [IsLocalRing W] (k r : ℕ) : Type :=
  GL (Fin k) W ⧸ parahoric W (twoBlock k r)

/-! ### Linear algebra and divisibility -/

/-- Vectors with dual rows are independent modulo the maximal ideal. Let the columns `j ∈ s` of `Q`
have dual rows in `R`, that is, column `j` of `R * Q` is the `j`-th unit vector. Suppose that for
each `x ∈ X` the block `i ↦ Q (x, i) j` of such a column reduces into the subspace `S` over the
residue field. Then `s` has at most `|X| dim S` elements. -/
lemma card_le_mul_finrank_of_dual_rows {O X I E : Type*} [CommRing O] [IsLocalRing O] [Fintype X]
    [Fintype I] [DecidableEq E] (Q : Matrix (X × I) E O) (R : Matrix E (X × I) O) {s : Finset E}
    {S : Submodule (ResidueField O) (I → ResidueField O)}
    (h_dual : ∀ j ∈ s, ∀ i : E, (R * Q) i j = if i = j then 1 else 0)
    (h_mem : ∀ j ∈ s, ∀ x : X, (fun i : I ↦ residue O (Q (x, i) j)) ∈ S) :
    #s ≤ Fintype.card X * finrank (ResidueField O) S := by
  let v (j : s) (x : X) : S := ⟨fun i ↦ residue O (Q (x, i) j), h_mem j (coe_mem j) x⟩
  have h_indep : LinearIndependent (ResidueField O) v := by
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have h_entry (y : X × I) : ∑ j : s, c j * residue O (Q y j) = 0 := by
      simpa [v] using congrArg (fun f : X → S ↦ S.subtype (f y.1) y.2) hc
    -- Pair the relation with row `i` of `R`: only the coefficient `c i` survives.
    calc c i = ∑ j : s, c j * residue O ((R * Q) i j) := by
          simp [h_dual, apply_ite (residue O)]
      _ = ∑ y : X × I, residue O (R i y) * ∑ j : s, c j * residue O (Q y j) := by
          simp only [Matrix.mul_apply, map_sum, map_mul, mul_sum, mul_left_comm]
          exact sum_comm
      _ = 0 := by simp only [h_entry, mul_zero, sum_const_zero]
  simpa [finrank_pi_fintype] using h_indep.fintype_card_le_finrank

/-- If every `t i` divides `w ^ x`, then their product divides `w ^ l`, where `l` counts the pairs
`(i, δ)` with `δ < x` such that `t i` does not divide `w ^ δ`. -/
lemma prod_dvd_pow_sum_card {O I : Type*} [CommRing O] [DecidableRel fun y z : O ↦ y ∣ z]
    [Fintype I] {t : I → O} {w : O} {x : ℕ} (ht : ∀ i : I, t i ∣ w ^ x) :
    ∏ i : I, t i ∣ w ^ ∑ δ ∈ range x, #{i : I | ¬t i ∣ w ^ δ} := by
  -- The least `l` with `t i ∣ w ^ l` is at most the number of `δ < x` with `¬t i ∣ w ^ δ`.
  have h_one (i : I) : t i ∣ w ^ #{δ ∈ range x | ¬t i ∣ w ^ δ} := by
    have h_ex : ∃ l : ℕ, t i ∣ w ^ l := ⟨x, ht i⟩
    have h_range : range (Nat.find h_ex) ⊆ {δ ∈ range x | ¬t i ∣ w ^ δ} := by
      simp only [subset_iff, mem_filter, Finset.mem_range]
      exact fun δ hδ ↦ ⟨hδ.trans_le (Nat.find_min' h_ex (ht i)), Nat.find_min h_ex hδ⟩
    refine (Nat.find_spec h_ex).trans (pow_dvd_pow w ?_)
    simpa only [Finset.card_range] using card_le_card h_range
  have h_count : ∑ i : I, #{δ ∈ range x | ¬t i ∣ w ^ δ} =
      ∑ δ ∈ range x, #{i : I | ¬t i ∣ w ^ δ} := by simp only [card_filter, sum_comm (s := range x)]
  rw [← h_count, ← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun i _ ↦ h_one i

/-- Cancelling a power of `w ≠ 0` in a divisibility: if `w ^ m` divides `w ^ d * x`, then
`w ^ (m - d)` divides `x`, with truncated subtraction. -/
lemma pow_sub_dvd_of_pow_dvd_pow_mul {O : Type} [CommRing O] [IsDomain O] {w x : O} (hw : w ≠ 0)
    {m d : ℕ} (h_dvd : w ^ m ∣ w ^ d * x) : w ^ (m - d) ∣ x := by
  obtain hmd | hdm := le_total m d
  · simp [Nat.sub_eq_zero_of_le hmd]
  · rwa [← Nat.add_sub_cancel' hdm, pow_add, mul_dvd_mul_iff_left (pow_ne_zero d hw)] at h_dvd

/-! ### The two lattices of forms -/

namespace FrobeniusCycle

section Edges
variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  (T : FrobeniusCycle N W O)

/-- A coefficient vector `v` lies in `T.translatesIn n τ I B` if and only if its translates by the
Levi subgroup of the labelling `τ` have their coefficients at the exponents in `B` in `I`. -/
lemma mem_translatesIn_iff {τ : Fin k → ℕ} {I : Ideal O} {B : Set (Exponents N k n)}
    {v : Exponents N k n → O} :
    v ∈ T.translatesIn n τ I B ↔ ∀ g ∈ levi W τ, ∀ β ∈ B, (T.letterRep n g *ᵥ v) β ∈ I :=
  Iff.rfl

/-- Let `v` be a coefficient vector whose translates `T.letterRep n g *ᵥ v`, for `g` in the Levi
subgroup of the labelling `τ`, have their coefficients at the exponents in `B` in the maximal ideal
of `O`. Then the translates of the reduction of `v`, for the Frobenius cycle pushed to the residue
field, have their coefficients at `B` in the zero ideal. -/
lemma residue_mem_translatesIn [IsLocalRing O] {τ : Fin k → ℕ} {B : Set (Exponents N k n)}
    {v : Exponents N k n → O} (hv : v ∈ T.translatesIn n τ (maximalIdeal O) B) :
    (fun β : Exponents N k n ↦ residue O (v β)) ∈
      (T.map (residue O)).translatesIn n τ (⊥ : Ideal (ResidueField O)) B := by
  rw [mem_translatesIn_iff] at hv ⊢
  intro g hg β hβ
  have h_residue : ((T.map (residue O)).letterRep n g *ᵥ fun α ↦ residue O (v α)) β =
      residue O ((T.letterRep n g *ᵥ v) β) := by simp [letterRep_map, mulVec, dotProduct]
  simpa only [h_residue, Submodule.mem_bot, residue_eq_zero_iff] using hv g hg β hβ

/-! ### Stability of the two lattices of forms -/

/-! ### One edge -/

/-- The matrix that takes coefficients in the monomials `z ^ β` to coefficients in the normalized
monomials `w ^ (-depth β) z ^ β`, which form a basis of the halfway lattice of the edge. It is
diagonal with entries `w ^ depth β`, where `depth β` is the degree of `z ^ β` in the deep
variables. The variable `b` of the letter `s`, with `b` counted from `0`, is deep if `s` is even
and `r ≤ b`, or `s` is odd and `b < r`. -/
def depthScaling (k n r : ℕ) : Matrix (Exponents N k n) (Exponents N k n) O :=
  diagonal fun β : Exponents N k n ↦ T.sqrtPrime ^ T.depth k n r β

/-- The normalized coefficient at `β`, namely the `β` entry of `T.depthScaling k n r *ᵥ h`, is
`T.sqrtPrime ^ T.depth k n r β` times the coefficient `h β`. -/
lemma depthScaling_mulVec_apply (r : ℕ) (h : Exponents N k n → O) (β : Exponents N k n) :
    (T.depthScaling k n r *ᵥ h) β = T.sqrtPrime ^ T.depth k n r β * h β := mulVec_diagonal _ h β

/-- The matrix `T.depthScaling k n r` scales the deep variables of each letter by `T.sqrtPrime`.
These are the variables where `T.deepIndicator r` is `1`. It is the Kronecker product over the
letters `s` of the `n`-th symmetric powers of the diagonal matrices with entry `T.sqrtPrime` at the
deep variables and `1` at the others. -/
lemma depthScaling_eq_kroneckerPi (r : ℕ) :
    T.depthScaling k n r = kroneckerPi fun s : ZMod N ↦
      symPowMatrix n (diagonal fun b : Fin k ↦ T.sqrtPrime ^ T.deepIndicator r (b, s)) :=
  T.diagonal_pow_depth T.sqrtPrime

/-- The stabilizer of the edge preserves its halfway lattice, spanned by the monomials
`w ^ (-depth β) z ^ β`. The diagonal matrix `Δ = T.depthScaling k n r` has entries `w ^ depth β`. If
`u` lies in the parahoric subgroup for the blocks of sizes `r` and `k - r`, which stabilizes the
edge, then `Δ ρ(u) = A Δ` for a matrix `A` over `O`. -/
lemma exists_depthScaling_mul_letterRep_eq {r : ℕ} {u : GL (Fin k) W}
    (hu : u ∈ parahoric W (twoBlock k r)) :
    ∃ A : Matrix (Exponents N k n) (Exponents N k n) O,
      T.depthScaling k n r * T.letterRep n u = A * T.depthScaling k n r := by
  -- The entries in a shallow row and a deep column are divisible by `p = w ^ 2`.
  have h_dvd (s : ZMod N) (i j : Fin k) : T.sqrtPrime ^ T.deepIndicator r (j, s) ∣
      T.sqrtPrime ^ T.deepIndicator r (i, s) * T.letterMatrix s u i j := by
    obtain hij | hij := le_or_gt (T.deepIndicator r (j, s)) (T.deepIndicator r (i, s))
    · exact (pow_dvd_pow T.sqrtPrime hij).mul_right _
    · -- The deep block is the second one for `s` even and the first one for `s` odd.
      have h_even (hs : T.isEven s = true) : twoBlock k r i < twoBlock k r j := by
        grind [deepIndicator, twoBlock]
      have h_odd (hs : T.isEven s = false) : twoBlock k r j < twoBlock k r i := by
        grind [deepIndicator, twoBlock]
      have hp : T.sqrtPrime ^ 2 ∣ T.letterMatrix s u i j := by
        rw [T.sqrtPrime_sq]
        exact T.p_dvd_letterMatrix_of_mem_parahoric s hu i j h_even h_odd
      exact ((pow_dvd_pow T.sqrtPrime (by grind [deepIndicator])).trans hp).mul_left _
  -- The quotients form the integral matrix `A s` of the letter `s`.
  choose A hA using fun s i j ↦ exists_eq_mul_left_of_dvd (h_dvd s i j)
  have h_letter (s : ZMod N) :
      (diagonal fun b : Fin k ↦ T.sqrtPrime ^ T.deepIndicator r (b, s)) * T.letterMatrix s u =
        of (A s) * diagonal fun b : Fin k ↦ T.sqrtPrime ^ T.deepIndicator r (b, s) :=
    Matrix.ext fun i j ↦ by rw [diagonal_mul, mul_diagonal, hA, of_apply]
  refine ⟨kroneckerPi fun s : ZMod N ↦ symPowMatrix n (of (A s)), ?_⟩
  simp only [depthScaling_eq_kroneckerPi, letterRep_apply, ← kroneckerPi_mul, ← map_mul, h_letter]

omit [NeZero N] in
/-- If `g` lies in the Levi subgroup of the labelling `τ`, then the matrix of `g` on the letter `s`,
the image of `g` or of its inverse transpose, vanishes at `(i, j)` when `τ i ≠ τ j`. -/
lemma letterMatrix_eq_zero_of_mem_levi {τ : Fin k → ℕ} {g : GL (Fin k) W} (hg : g ∈ levi W τ)
    (s : ZMod N) {i j : Fin k} (hij : τ i ≠ τ j) : T.letterMatrix s g i j = 0 := by
  have h_inv : g⁻¹ j i = 0 := inv_mem hg j i hij.symm
  rw [letterMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp only [transpose_apply, hg i j hij, h_inv, map_zero]

/-- The block diagonal subgroup preserves depth. Here `T` is a Frobenius cycle, with letters
`s ∈ ℤ/N`, alternately even and odd, and `w = T.sqrtPrime` a square root of its prime. The matrix
`T.letterRep n g` acts on the coefficient vectors of forms of degree `n` in each letter, in `k`
variables, by the image of `g` in even letters and of its inverse transpose in odd letters. Let
`g ∈ GL_k(W)` be block diagonal with blocks of sizes `r` and `k - r` (`levi W (twoBlock k r)`).
Then this matrix commutes with the diagonal matrix `T.depthScaling k n r`, whose entry at the
exponent `β` is `w ^ depth β`, where `depth β` is the degree in the variables of index `b ≥ r` in
even letters and `b < r` in odd letters. -/
lemma commute_depthScaling_letterRep {r : ℕ} {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r)) :
    Commute (T.depthScaling k n r) (T.letterRep n g) := by
  have h_letter (s : ZMod N) :
      (diagonal fun b : Fin k ↦ T.sqrtPrime ^ T.deepIndicator r (b, s)) * T.letterMatrix s g =
        T.letterMatrix s g * diagonal fun b : Fin k ↦ T.sqrtPrime ^ T.deepIndicator r (b, s) := by
    ext i j
    rw [diagonal_mul, mul_diagonal, mul_comm]
    by_cases hij : twoBlock k r i = twoBlock k r j
    · have h_depth : T.deepIndicator r (i, s) = T.deepIndicator r (j, s) := by
        grind [deepIndicator, twoBlock]
      rw [h_depth]
    · simp [T.letterMatrix_eq_zero_of_mem_levi hg s hij]
  simp only [commute_iff_eq, depthScaling_eq_kroneckerPi, letterRep_apply, ← kroneckerPi_mul,
    ← map_mul, h_letter]

/-- The forms that lie in the halfway lattices of all edges from the origin, in the normalized
coefficients `v` of one edge. The form is `w ^ (-m) h` for an integral form `h`; every edge from
the origin has an adapted basis in which it becomes a translate by some `g ∈ GL_k(W)`, and the
normalized coefficients of all these translates are integral. -/
def allEdgesForms (k n r : ℕ) : Submodule O (Exponents N k n → O) where
  carrier := {v : Exponents N k n → O | ∃ (m : ℕ) (h : Exponents N k n → O),
    T.sqrtPrime ^ m • v = T.depthScaling k n r *ᵥ h ∧
    ∀ (g : GL (Fin k) W) (β : Exponents N k n),
      T.sqrtPrime ^ m ∣ (T.depthScaling k n r *ᵥ T.letterRep n g *ᵥ h) β}
  add_mem' := by
    rintro v v' ⟨m, h, hv, h_dvd⟩ ⟨m', h', hv', h_dvd'⟩
    refine ⟨m + m', T.sqrtPrime ^ m' • h + T.sqrtPrime ^ m • h', ?_, fun g β ↦ ?_⟩
    · simp only [mulVec_add, mulVec_smul, ← hv, ← hv', pow_add]
      module
    · simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_add]
      exact dvd_add (by simpa [mul_comm] using mul_dvd_mul_left (T.sqrtPrime ^ m') (h_dvd g β))
        (mul_dvd_mul_left _ (h_dvd' g β))
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  smul_mem' := by
    rintro c v ⟨m, h, hv, h_dvd⟩
    refine ⟨m, c • h, ?_, fun g β ↦ ?_⟩
    · rw [mulVec_smul, ← hv, smul_comm]
    · simpa only [mulVec_smul, Pi.smul_apply, smul_eq_mul] using (h_dvd g β).mul_left c

/-! ### Duality -/

/-- The number `c₀ = k² log_p q`, where `q = p ^ (T.frobExp * N)` is the size of the residue field
of `W`. Here `T.frobExp` is the exponent of the power `P = p ^ T.frobExp` that links consecutive
letters: the ring map of the letter `s + 1` is the `P`-th power of that of `s` modulo `p`. A
multinomial coefficient of degree less than `q` with at most `k²` parts has `p`-adic valuation at
most `c₀`. -/
def multinomialExponent (k : ℕ) : ℕ := k ^ 2 * (T.frobExp * N)

/-- The weights `b` define a pairing `⟨h, h'⟩ = ∑_β h'_β b_β h_β` on coefficient vectors for which
the matrices `ρ(g) = T.letterRep n g` and `ρ(gᵀ)` are adjoint, and the vector `b'` inverts `b` up to
the factor `p ^ (N c₀)`, where `c₀ = T.multinomialExponent k`. It is used as the pairing, in
normalized coefficients, of the halfway lattices of an edge and of the edge of dual lattices. -/
structure IsEdgePairing (b b' : Exponents N k n → O) : Prop where
  /-- The adjoint of `ρ(g)` is `ρ(gᵀ)`: entry by entry, `diag(b) ρ(gᵀ) = ρ(g)ᵀ diag(b)`. -/
  adjoint : ∀ (g : GL (Fin k) W) (α β : Exponents N k n),
    b β * T.letterRep n (transposeGL g) β α = b α * T.letterRep n g α β
  /-- The pairing is perfect up to `p ^ (N c₀)`. -/
  mul_eq_pow : ∀ β : Exponents N k n, b β * b' β = (T.p : O) ^ (N * T.multinomialExponent k)

/-- Let `⟨h, h'⟩ = ∑_β h'_β b_β h_β`, where the weights `b` satisfy `diag(b) ρ(gᵀ) = ρ(g)ᵀ diag(b)`
for `ρ = T.letterRep n`. Then translation by `g` is adjoint to translation by the transpose of `g`:
`⟨ρ(g) h, h'⟩ = ⟨h, ρ(gᵀ) h'⟩`. -/
lemma IsEdgePairing.dotProduct_letterRep_mulVec {T : FrobeniusCycle N W O}
    {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') (g : GL (Fin k) W)
    (h h' : Exponents N k n → O) :
    h' ⬝ᵥ (b * T.letterRep n g *ᵥ h) = (T.letterRep n (transposeGL g) *ᵥ h') ⬝ᵥ (b * h) := by
  have h_diag (v : Exponents N k n → O) : b * v = diagonal b *ᵥ v :=
    funext fun β ↦ (mulVec_diagonal b v β).symm
  have h_adj : diagonal b * T.letterRep n g = (T.letterRep n (transposeGL g))ᵀ * diagonal b :=
    Matrix.ext fun α β ↦ by rw [diagonal_mul, mul_diagonal, transpose_apply, ← hb.adjoint, mul_comm]
  rw [h_diag, h_diag, mulVec_mulVec, h_adj, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The pairing `⟨h, h'⟩ = ∑_β h'_β b_β h_β` is perfect up to `p ^ (N c₀)`, where
`c₀ = T.multinomialExponent k` and `b_β b'_β = p ^ (N c₀)` for all `β`: every linear form
`h' ↦ h' ⬝ᵥ η`, times `p ^ (N c₀)`, is the pairing with the vector `h = b' * η`. -/
lemma IsEdgePairing.pairing_mul_eq_pow_mul_dotProduct {T : FrobeniusCycle N W O}
    {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') (η h' : Exponents N k n → O) :
    h' ⬝ᵥ (b * (b' * η)) = (T.p : O) ^ (N * T.multinomialExponent k) * h' ⬝ᵥ η := by
  have h_mul : b * (b' * η) = (T.p : O) ^ (N * T.multinomialExponent k) • η :=
    funext fun β ↦ by simp [← mul_assoc, hb.mul_eq_pow]
  simp [h_mul]

/-! ### Functions on edges -/

section Global

variable {X E : Type*} [Fintype X] [DecidableEq X]

/-- The map from the integral functions on the set `X` of origins to the functions on the set `E`
of edges. The edge `e` has the origin `src e`, and `g e` passes to a basis adapted to `e`. The
value at `e` is the vector of normalized coefficients of the translate by `g e` of the value at
`src e`. -/
def edgeRestriction (n r : ℕ) (src : E → X) (g : E → GL (Fin k) W) :
    Matrix (E × Exponents N k n) (X × Exponents N k n) O :=
  of fun (x : E × Exponents N k n) (y : X × Exponents N k n) ↦
    if src x.1 = y.1 then (T.depthScaling k n r * T.letterRep n (g x.1)) x.2 y.2 else 0

/-- The functions `ψ` on edges, with values in the halfway lattices, that depend only on the origin:
some `sqrtPrime ^ m • ψ` is the image under `edgeRestriction` of an integral function `φ` on
origins. -/
def originFunctions (n r : ℕ) (src : E → X) (g : E → GL (Fin k) W) :
    Submodule O (E × Exponents N k n → O) where
  carrier := {ψ : E × Exponents N k n → O | ∃ (m : ℕ) (φ : X × Exponents N k n → O),
    T.sqrtPrime ^ m • ψ = T.edgeRestriction n r src g *ᵥ φ}
  add_mem' := by
    rintro ψ ψ' ⟨m, φ, hψ⟩ ⟨m', φ', hψ'⟩
    refine ⟨m + m', T.sqrtPrime ^ m' • φ + T.sqrtPrime ^ m • φ', ?_⟩
    rw [mulVec_add, mulVec_smul, mulVec_smul, ← hψ, ← hψ', pow_add]
    module
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c ψ ⟨m, φ, hψ⟩
    exact ⟨m, c • φ, by rw [mulVec_smul, ← hψ, smul_comm]⟩

/-- The value at `(e, β)` of `T.edgeRestriction n r src g *ᵥ φ` is the `β` entry of `Δ ρ(g e)`
applied to `α ↦ φ (src e, α)`, where `Δ = T.depthScaling k n r` and `ρ = T.letterRep n`. So it is
the translate by `g e` of the value of `φ` at the origin `src e` of the edge `e`, with coefficients
rescaled by powers of `T.sqrtPrime`. -/
lemma edgeRestriction_mulVec_apply {r : ℕ} {src : E → X} {g : E → GL (Fin k) W}
    (φ : X × Exponents N k n → O) (e : E) (β : Exponents N k n) :
    (T.edgeRestriction n r src g *ᵥ φ) (e, β) =
      (T.depthScaling k n r *ᵥ T.letterRep n (g e) *ᵥ
        fun α : Exponents N k n ↦ φ (src e, α)) β := by
  rw [mulVec_mulVec]
  simp [edgeRestriction, mulVec, dotProduct, sum_prod_type]

omit [Fintype X] in
/-- The transpose of `edgeRestriction`: its value on `ψ` at the origin `x` is the sum over the edges
`e` from `x` of `(Δ ρ(g e))ᵀ ψ(e)`, where `Δ = T.depthScaling k n r` and `ρ = T.letterRep n`. -/
lemma transpose_edgeRestriction_mulVec [Fintype E] {r : ℕ} {src : E → X} {g : E → GL (Fin k) W}
    (ψ : E × Exponents N k n → O) (x : X) (α : Exponents N k n) :
    ((T.edgeRestriction n r src g)ᵀ *ᵥ ψ) (x, α) = ∑ e : E with src e = x,
      ((T.depthScaling k n r * T.letterRep n (g e))ᵀ *ᵥ
        fun β : Exponents N k n ↦ ψ (e, β)) α := by
  simp [edgeRestriction, mulVec, dotProduct, Fintype.sum_prod_type, sum_filter, -transpose_mul]

/-- From edges to all bases. Let the edge `e : E` have the origin `src e : X` and a change of basis
`g e ∈ GL_k(W)`. With `ρ = T.letterRep n` and the diagonal matrix `Δ = T.depthScaling k n r`, which
multiplies the coefficient at `β` by `T.sqrtPrime ^ depth β`, the restriction
`T.edgeRestriction n r src g` sends `φ` to the function with value `Δ ρ(g e) φ(src e)` at `e`.
Suppose that every edge from every origin occurs: each pair of a point of `X` and a left coset of
the parahoric subgroup for the blocks of sizes `r` and `k - r` (`ParahoricCosets`) is
`(src e, (g e)⁻¹)` for some `e`. If `z` divides every coefficient of the restriction of `φ`, then it
divides those of `Δ ρ(γ) φ(y)` for all `y ∈ X` and `γ ∈ GL_k(W)`. -/
lemma dvd_depthScaling_mulVec_of_dvd_edgeRestriction {r : ℕ} {src : E → X} {g : E → GL (Fin k) W}
    (h_surj : Surjective fun e : E ↦ ((src e, ↑(g e)⁻¹) : X × ParahoricCosets W k r))
    {z : O} {φ : X × Exponents N k n → O}
    (hz : ∀ x : E × Exponents N k n, z ∣ (T.edgeRestriction n r src g *ᵥ φ) x) (y : X)
    (γ : GL (Fin k) W) (β : Exponents N k n) :
    z ∣ (T.depthScaling k n r *ᵥ T.letterRep n γ *ᵥ fun α : Exponents N k n ↦ φ (y, α)) β := by
  -- Write `γ = u * g e` with `u` parahoric and `src e = y`.
  obtain ⟨e, rfl, he⟩ : ∃ e : E, src e = y ∧ g e * γ⁻¹ ∈ parahoric W (twoBlock k r) := by
    simpa [QuotientGroup.eq] using h_surj (y, ↑γ⁻¹)
  have hu : γ * (g e)⁻¹ ∈ parahoric W (twoBlock k r) := by simpa using inv_mem he
  obtain ⟨A, hA : T.depthScaling k n r * T.letterRep n (γ * (g e)⁻¹) = A * T.depthScaling k n r⟩ :=
    T.exists_depthScaling_mul_letterRep_eq hu
  have h_translate : T.depthScaling k n r * T.letterRep n γ =
      A * (T.depthScaling k n r * T.letterRep n (g e)) := by
    rw [← mul_assoc, ← hA, mul_assoc, ← map_mul, inv_mul_cancel_right]
  rw [mulVec_mulVec, h_translate, ← mulVec_mulVec, ← mulVec_mulVec]
  refine dvd_sum fun α _ ↦ Dvd.dvd.mul_left ?_ _
  simpa only [edgeRestriction_mulVec_apply] using hz (e, α)

/-- Let `ψ` be in `T.originFunctions n r src g`: for some `m`, the multiple `w ^ m • ψ` is the
restriction to edges (`edgeRestriction`) of a function `φ` on the origins with values in `O`, where
`w = T.sqrtPrime` and the value of the restriction at the edge `e` is `Δ ρ(g e) φ(src e)`, for
`Δ = T.depthScaling k n r` and `ρ = T.letterRep n`. Suppose that every edge from every origin
occurs: each pair of a point of `X` and a left coset of the parahoric subgroup is
`(src e, (g e)⁻¹)` for some `e`. Then each value `v = ψ(e)` lies in the halfway lattices of all
edges (`allEdgesForms`): for some `m` and some `h` with `w ^ m • v = Δ h`, the power `w ^ m`
divides all coefficients of `Δ ρ(γ) h` for every `γ ∈ GL_k(W)`. -/
lemma apply_mem_allEdgesForms {r : ℕ} {src : E → X} {g : E → GL (Fin k) W}
    (h_surj : Surjective fun e : E ↦ ((src e, ↑(g e)⁻¹) : X × ParahoricCosets W k r))
    {ψ : E × Exponents N k n → O} (hψ : ψ ∈ T.originFunctions n r src g) (e : E) :
    (fun β : Exponents N k n ↦ ψ (e, β)) ∈ T.allEdgesForms k n r := by
  obtain ⟨m, φ, hφ : T.sqrtPrime ^ m • ψ = T.edgeRestriction n r src g *ᵥ φ⟩ := hψ
  refine ⟨m, T.letterRep n (g e) *ᵥ fun α : Exponents N k n ↦ φ (src e, α), ?_, fun γ β ↦ ?_⟩
  · exact funext fun β ↦ by simp [← edgeRestriction_mulVec_apply, ← hφ]
  · rw [mulVec_mulVec _ (T.letterRep n γ), ← map_mul]
    exact T.dvd_depthScaling_mulVec_of_dvd_edgeRestriction h_surj (fun x ↦ by simp [← hφ])
      (src e) (γ * g e) β

/-- If `z` divides `c` times every entry of one column of an invertible matrix, it divides `c`. -/
lemma dvd_of_forall_dvd_mul_inv_apply {I : Type*} [Fintype I] [DecidableEq I] (P : GL I O)
    {z c : O} {i : I} (h_col : ∀ j : I, z ∣ c * P⁻¹.val j i) : z ∣ c := by
  have h_diag : ∑ j : I, P.val i j * (c * P⁻¹.val j i) = c := by
    simp only [mul_left_comm, ← mul_sum, ← Matrix.mul_apply, P.mul_inv, one_apply_eq, mul_one]
  rw [← h_diag]
  exact dvd_sum fun j _ ↦ (h_col j).mul_left _

/-- Let the edge `e : E` have the origin `src e : X` and a change of basis `g e ∈ GL_k(W)`. Let
`T.edgeRestriction n r src g` be the matrix that sends a function `φ` on origins to
`e ↦ Δ ρ(g e) φ(src e)`, for `ρ = T.letterRep n` and `Δ = T.depthScaling k n r`, and let
`T.originFunctions n r src g` be the module of the `ψ` with `T.sqrtPrime ^ m • ψ` in its image for
some `m`. If `O` is a domain of characteristic zero, `Q` has a left inverse `R` and this matrix
factors as `Q * d`, then `Q R` fixes every such `ψ`. -/
lemma mulVec_mulVec_eq_self_of_mem_originFunctions [Fintype E] {r : ℕ} {src : E → X}
    {g : E → GL (Fin k) W} [IsDomain O] [CharZero O]
    {Q : Matrix (E × Exponents N k n) (X × Exponents N k n) O}
    {R : Matrix (X × Exponents N k n) (E × Exponents N k n) O}
    {d : Matrix (X × Exponents N k n) (X × Exponents N k n) O} (hRQ : R * Q = 1)
    (hQd : Q * d = T.edgeRestriction n r src g) {ψ : E × Exponents N k n → O}
    (hψ : ψ ∈ T.originFunctions n r src g) :
    Q *ᵥ R *ᵥ ψ = ψ := by
  obtain ⟨m, φ, hφ : T.sqrtPrime ^ m • ψ = T.edgeRestriction n r src g *ᵥ φ⟩ := hψ
  refine smul_right_injective _ (pow_ne_zero m T.sqrtPrime_ne_zero)
    (?_ : T.sqrtPrime ^ m • Q *ᵥ R *ᵥ ψ = T.sqrtPrime ^ m • ψ)
  -- Both sides become `Q (d φ)`, as `R Q = 1`.
  rw [← mulVec_smul, ← mulVec_smul, hφ, ← hQd, ← mulVec_mulVec, mulVec_mulVec _ R, hRQ, one_mulVec]

end Global

end Edges

/-! ### Large defect -/

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
variable (T : FrobeniusCycle N W O) [IsDomain O] [CharZero O]
variable {a r : Fin k}

/-- A large defect forces a divisible coefficient. Let `O` be a domain of characteristic zero, `T` a
Frobenius cycle and `w = T.sqrtPrime`, so `w ^ 2 = p`. Let `a < r` be indices of variables, so `a`
is in the first and `r` in the second of the blocks `b < r`, `b ≥ r`. In a letter `s` let
`(u_s, ū_s)` be `(r, a)` if `s` is even and `(a, r)` if it is odd. The defect of `β` at the letter
`i`, which is its weight for `T.defectWeight i a r`, is `β_i(u_i) + ∑_s P ^ ((s - i) mod N)
(β_s(u_s) - β_s(ū_s)) / (q - 1)`, for `P = p ^ T.frobExp` and `q = P ^ N`.

If `w ^ m` divides `w ^ depth β * (ρ(g) F) β` for all `g` and `β`, where `ρ = T.letterRep n`, then
`w ^ (m + j)` divides it at the exponents `β` of defect at least `3 j`. -/
lemma pow_add_dvd_of_le_defect {m j : ℕ} (i : ZMod N) (ha : a < r) {F : Exponents N k n → O}
    (hF : ∀ (g : GL (Fin k) W) (β : Exponents N k n),
      T.sqrtPrime ^ m ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β)
    {β : Exponents N k n} {g : GL (Fin k) W}
    (hβ : 3 * j ≤ (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ (m + j) ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β := by
  -- The depth rises by `1` along the root `(a, r)` in each letter.
  have h_depth (δ : Exponents N k n) : (exponentOf δ).weight (fun x : Fin k × ZMod N ↦
      (T.deepIndicator r x : ℝ)) = T.depth k n r δ := by simp [depth, Finsupp.weight_eq_sum]
  have h_step (s : ZMod N) :
      (T.deepIndicator r (T.rootVar a r s) : ℝ) - T.deepIndicator r (T.rootVar r a s) = 1 := by
    by_cases h_even : T.isEven s <;> simp [deepIndicator, rootVar, h_even, ha]
  have h_translates (γ : GL (Fin k) W) (_ : γ ∈ rootSL W a r) :
      T.polyAction γ (polyOfCoeffs (T.letterRep n g *ᵥ F)) ∈
        gaussFiltration (adicFiltration T.sqrtPrime)
          (fun x : Fin k × ZMod N ↦ (T.deepIndicator r x : ℝ)) m := by
    rw [polyAction_polyOfCoeffs, mulVec_mulVec, ← map_mul, polyOfCoeffs, LinearMap.sum_apply]
    refine _root_.sum_mem fun δ _ ↦ monomial_mem_gaussFiltration ?_
    change T.sqrtPrime ^ ⌈m - (exponentOf δ).weight fun x ↦ (T.deepIndicator r x : ℝ)⌉₊ ∣ _
    rw [h_depth, Nat.ceil_sub_natCast, Nat.ceil_natCast]
    exact pow_sub_dvd_of_pow_dvd_pow_mul T.sqrtPrime_ne_zero (hF (γ * g) δ)
  -- Hence the depth may be lowered by a third of the defect.
  set defect : ℝ := (exponentOf β).weight (T.defectWeight i a r) with h_defect
  have h_gain : T.sqrtPrime ^ ⌈m - (T.depth k n r β - defect / 3)⌉₊ ∣ (T.letterRep n g *ᵥ F) β := by
    simpa [h_defect, weight_sub_defectWeight_div_three, h_depth, polyOfCoeffs, coeff_sum] using
      T.mem_gaussFiltration_sub_defect_div_three i ha.ne h_step h_translates (exponentOf β)
  have h_exponent : m + j ≤ T.depth k n r β + ⌈m - (T.depth k n r β - defect / 3)⌉₊ := by
    rify
    linarith [Nat.le_ceil (m - (T.depth k n r β - defect / 3))]
  exact (pow_dvd_pow T.sqrtPrime h_exponent).trans
    (by simpa only [pow_add] using mul_dvd_mul_left _ h_gain)

/-- Let `O` be a domain of characteristic zero, `w = T.sqrtPrime` the square root of the prime of
the Frobenius cycle `T`, and `a < r` indices of variables, one in each of the blocks `b < r`,
`b ≥ r`. Let `v` lie in `T.allEdgesForms k n r`: for some `m` and some `h` with `w ^ m • v = Δ h`,
the power `w ^ m` divides all coefficients of `Δ ρ(γ) h` for every `γ ∈ GL_k(W)`. Here
`ρ = T.letterRep n` and `Δ = T.depthScaling k n r` multiplies the coefficient at `β` by
`w ^ depth β`. Let `g` be block diagonal (`levi`). If `β` has defect at least `3 j` at the letter
`i`, that is, `β_i(u_i) + ∑_s P ^ ((s - i) mod N) (β_s(u_s) - β_s(ū_s)) / (q - 1) ≥ 3 j` with
`(u_s, ū_s)` equal to `(r, a)` for even and `(a, r)` for odd `s` (`T.defectWeight i a r`;
`P = p ^ T.frobExp`, `q = P ^ N`), then `w ^ j` divides the coefficient at `β` of `ρ(g) v`. -/
lemma pow_dvd_letterRep_mulVec_of_mem_allEdgesForms (ha : a < r) {v : Exponents N k n → O}
    (hv : v ∈ T.allEdgesForms k n r) {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r)) {j : ℕ}
    {i : ZMod N} {β : Exponents N k n}
    (hβ : 3 * j ≤ (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ j ∣ (T.letterRep n g *ᵥ v) β := by
  obtain ⟨m, F, hvF : T.sqrtPrime ^ m • v = T.depthScaling k n r *ᵥ F, h_dvd⟩ := hv
  have h_normalized (γ : GL (Fin k) W) (δ : Exponents N k n) :
      T.sqrtPrime ^ m ∣ T.sqrtPrime ^ T.depth k n r δ * (T.letterRep n γ *ᵥ F) δ := by
    simpa only [depthScaling_mulVec_apply] using h_dvd γ δ
  have h_translate : T.sqrtPrime ^ m * (T.letterRep n g *ᵥ v) β =
      T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β :=
    calc T.sqrtPrime ^ m * (T.letterRep n g *ᵥ v) β
      _ = (T.letterRep n g *ᵥ T.depthScaling k n r *ᵥ F) β := by simp [← hvF, mulVec_smul]
      _ = T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β := by
          rw [mulVec_mulVec, ← (T.commute_depthScaling_letterRep hg).eq, ← mulVec_mulVec,
            depthScaling_mulVec_apply]
  rw [← mul_dvd_mul_iff_left (pow_ne_zero m T.sqrtPrime_ne_zero), ← pow_add, h_translate]
  exact T.pow_add_dvd_of_le_defect i ha h_normalized hβ

/-- Let `O` be a domain of characteristic zero. The forms in the halfway lattices of all edges
(`allEdgesForms`) satisfy the conditions on an edge (`defectConditions`): their block diagonal
translates have, modulo `sqrtPrime ^ c`, no term of defect above `3 c*` along the root `(a, r)`,
where `c* = 3 k c` is `defectThreshold k c` and `a < r` are indices, one in each block. -/
lemma allEdgesForms_le_defectConditions (ha : a < r) (c : ℕ) :
    T.allEdgesForms k n r ≤ T.defectConditions n a r (span {T.sqrtPrime ^ c})
      (3 * defectThreshold k c) := by
  rintro v hv g hg β ⟨i, h_defect :
    (3 * defectThreshold k c : ℝ) < (exponentOf β).weight (T.defectWeight i a r)⟩
  have h_le : (3 * c : ℝ) ≤ defectThreshold k c := mod_cast three_mul_le_defectThreshold a.pos c
  exact mem_span_singleton.2
    (T.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms ha hv hg (j := c) (by linarith))

/-- Let `O` be a domain of characteristic zero, `w = T.sqrtPrime` (so `w ^ 2 = p`) and
`ρ = T.letterRep n`. Let `(b, b')` be an edge pairing: `ρ(g)` and `ρ(gᵀ)` are adjoint for
`∑_β h'_β b_β h_β`, and `b_β b'_β` is a fixed power of `p` (`IsEdgePairing`). Let `v` lie in
`T.allEdgesForms k n r`: for some `m` and some `h` with `w ^ m • v = Δ h`, the power `w ^ m` divides
all coefficients of `Δ ρ(γ) h` for every `γ`, where `Δ = T.depthScaling k n r`. Let `a < r` be
indices of variables, one in each of the blocks `b < r`, `b ≥ r`, let `g` be block diagonal, and let
`β` have defect above `c* = 3 k c` (`defectThreshold k c`) at the letter `i`. This defect, the
weight for `T.defectWeight i a r`, is `β_i(u_i) + ∑_s P ^ ((s - i) mod N) (β_s(u_s) -
β_s(ū_s)) / (q - 1)`, with `(u_s, ū_s) = (r, a)` for even and `(a, r)` for odd `s`,
`P = p ^ T.frobExp`, `q = P ^ N`. Then `w ^ c` divides the pairing, by the weights `b`, of `v` with
the image under `ρ(g)` of the unit vector at `β`. -/
lemma IsEdgePairing.pow_dvd_pairing_letterRep {b b' : Exponents N k n → O}
    (hb : T.IsEdgePairing b b') (ha : a < r) {v : Exponents N k n → O}
    (hv : v ∈ T.allEdgesForms k n r) {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r)) {c : ℕ}
    {i : ZMod N} {β : Exponents N k n}
    (hβ : defectThreshold k c < (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ c ∣ v ⬝ᵥ (b * T.letterRep n g *ᵥ Pi.single β 1) := by
  have hg' : transposeGL g ∈ levi W (twoBlock k r) := fun i j hij ↦ hg j i hij.symm
  -- The pairing is `b β` times the coefficient at `β` of the translate of `v` by the transpose.
  have h_pairing : v ⬝ᵥ (b * T.letterRep n g *ᵥ Pi.single β 1) =
      (T.letterRep n (transposeGL g) *ᵥ v) β * b β := by
    rw [hb.dotProduct_letterRep_mulVec]
    simp [dotProduct, Pi.single_apply]
  have h_le : (3 * c : ℝ) ≤ defectThreshold k c := mod_cast three_mul_le_defectThreshold a.pos c
  rw [h_pairing]
  exact (T.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms ha hv hg' (h_le.trans hβ.le)).mul_right _

end FrobeniusCycle

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.AveragingMap
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Average end GRHReadable.New.Average
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Averaging: removing the terms of large defect in all Levi translates at once

Fix a Frobenius cycle `T` over `W` and `O` (`New.FrobeniusCycle`; `N = 2 ℓ` letters, `P` a power of
the prime `p`, `w ^ 2 = p`) and an edge, with the Levi subgroup `G` of blocks of sizes `r` and
`k - r`. Forms are written in the normalized monomials of the edge with weights `b_β`, and
`⟨h, h'⟩ = ∑_β h'_β b_β h_β` is the pairing with the forms of the dual edge
(`New.FrobeniusCycle.IsEdgePairing`). Fix `c : ℕ` and put `c* = 3 k c` (`New.defectThreshold`) and
`c₀ = T.multinomialExponent k`. Let `O` be a valuation domain of characteristic `0` in which `p` is
not a unit, and let `P ^ ℓ` be large. The main result
`New.FrobeniusCycle.exists_average_mem_defectConditions_and_dvd_sub` gives a matrix `Av` such that
no `G(W)`-translate of `Av h` has a term of defect above `3 c*` modulo `w ^ c`, while
`⟨Av h, h'⟩ ≡ p ^ (N c₀) ⟨h, h'⟩` modulo `w ^ c` for all `h'` in the halfway lattices of all edges
from the origin of the dual edge (`New.FrobeniusCycle.allEdgesForms`).

Substitute generic matrices, one copy for each letter, in `h`
(`New.FrobeniusCycle.substitutionOperator`). For a set `J` of copies, `Av_J h`
(`New.FrobeniusCycle.partialAverage`) is obtained by applying the average (`New.Average.IsAverage`)
in the copies `j ∈ J` and `p ^ c₀` times the evaluation at `1` in the others. Then
`Av_∅ h = p ^ (N c₀) h`, and `Av` is `Av_J` for the set of all copies. A monomial in one copy is bad
if its row weight for `New.rootVector a r`, `r = a + 1`, is above `2 c* P ^ ℓ`. The substitution in
the frame `g ∈ G(W)` is the one formed from the factors
`New.FrobeniusCycle.conjFrobGenericMatrix g`.

* `New.FrobeniusCycle.contractOtherCopies`, `New.FrobeniusCycle.conjSubst_contractOtherCopies_one`:
  the linear forms are applied in all copies but one, in a frame `g`; the change of frame conjugates
  the remaining copy.
* `New.FrobeniusCycle.abs_weight_div_sub_defect_le`: let the forms be invariant under `G(W)`. If the
  coefficient of `α` in the entry `β` of `contractOtherCopies` is not divisible by `w ^ c`, then the
  row weight of `α` over `P ^ ℓ` is within `c*` of the defect of `β` at the letter `j + ℓ`, for the
  remaining copy `j`.
* `New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies`: hence a defect
  of `β` above `3 c*` makes `α` bad, and a bad `α` makes the defect exceed `c*`.
* `New.FrobeniusCycle.pow_dvd_pairing_partialAverage_insert_sub`: one more copy in `J` does not
  change the pairing modulo `w ^ c`. The main result adds these differences along a chain of
  subsets.

Notions from other files:
* `New.FrobeniusCycle.letterRep`: the matrix of `g ∈ GL_k(W)` on the forms, which have degree `n` in
  each letter and are twisted at the letter `s` by `T.embedding s`.
* `New.FrobeniusCycle.substitutionOperator`: the Kronecker product over the letters `s` of the
  matrices on forms of degree `n` that are built from given factors `ψ s d`; with
  `New.FrobeniusCycle.frobGenericMatrix` the factor is the entrywise power `P ^ d` of the copy
  `s - d` of the generic matrix, and odd letters take the cofactor matrix of the product.
* `New.Average.IsAverage`: a linear form that is invariant under conjugation by the Levi subgroup
  and vanishes on bad monomials. If a polynomial of bounded degree has all bad coefficients of its
  Levi conjugates in an ideal, the form agrees on it with a multiple of the evaluation at `1` modulo
  this ideal.
* `New.FrobeniusCycle.defectConditions`: the vectors whose `G(W)`-translates have their coefficients
  of defect above a bound in a given ideal.

## Relation to the literature

Linear forms on polynomials in a generic matrix that are invariant under the Levi subgroup split
evaluation at the identity by weight, up to a power of `p`. This gives a map into the forms without
terms of large defect that keeps the pairing up to `p ^ (N c₀)` modulo `w ^ c`. The Schur algebra as
dual of polynomials in a generic matrix, its spanning by finite points in low degree, and truncation
by weights are known in the literature. Related work: Benson–Doty, Schur–Weyl duality over finite
fields, 2009; Green, Polynomial representations of GL_n, 1980; Donkin, On Schur algebras and related
algebras I, 1986.
-/

noncomputable section

namespace New

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing _root_.Function _root_.Module _root_.Matrix.Module _root_.PiTensorProduct _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Average

/-! ### Tensor products of linear forms on polynomials -/

section TensorDual

variable {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A linear form on polynomials is determined by its values on the monomials. -/
lemma map_eq_sum_coeff_mul (m : Dual R (MvPolynomial σ R)) (ψ : MvPolynomial σ R) :
    m ψ = ∑ α ∈ ψ.support, ψ.coeff α * m (monomial α 1) := by
  conv_lhs => rw [ψ.as_sum, map_sum]
  exact sum_congr rfl fun α _ ↦ by
    rw [← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

/-- If for each exponent `α` either `z` divides the coefficient of `α` in `ψ` or the linear form `m`
vanishes on the monomial of exponent `α`, then `z` divides `m ψ`. -/
lemma dvd_map_of_forall_monomial {m : Dual R (MvPolynomial σ R)} {ψ : MvPolynomial σ R} {z : R}
    (h_all : ∀ α : σ →₀ ℕ, ¬z ∣ ψ.coeff α → m (monomial α 1) = 0) : z ∣ m ψ := by
  rw [map_eq_sum_coeff_mul]
  exact dvd_sum fun α _ ↦ by
    by_cases h_dvd : z ∣ ψ.coeff α <;> simp [h_all α, h_dvd, dvd_mul_of_dvd_left]

/-- The tensor product of linear forms `l j` on polynomials in disjoint blocks of variables: the
product of the forms on `⨂_ι R[X_σ]`, pulled back along `R[X_{ι × σ}] → ⨂_ι R[X_σ]`. -/
def tensorDual (l : ι → Dual R (MvPolynomial σ R)) : Dual R (MvPolynomial (ι × σ) R) :=
  dualDistrib (tprod R l) ∘ₗ
    (aeval fun v : ι × σ ↦ singleAlgHom v.1 (X v.2) :
      MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R).toLinearMap

/-- On a product of polynomials `f j`, one in each block, the tensor product of the forms `l j` is
the product of the values `l j (f j)`. -/
lemma tensorDual_prod_rename (l : ι → Dual R (MvPolynomial σ R)) (f : ι → MvPolynomial σ R) :
    tensorDual l (∏ j : ι, rename (fun v : σ ↦ (j, v)) (f j)) = ∏ j : ι, l j (f j) := by
  let Ψ : MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R :=
    aeval fun v : ι × σ ↦ singleAlgHom v.1 (X v.2)
  have h_block (j : ι) : Ψ.comp (rename fun v : σ ↦ (j, v)) =
      singleAlgHom (A := fun _ : ι ↦ MvPolynomial σ R) j := algHom_ext fun v ↦ by simp [Ψ]
  have hΨ : Ψ (∏ j : ι, rename (fun v : σ ↦ (j, v)) (f j)) = tprod R f := by
    simp [← Ψ.comp_apply, h_block, ← tprod_prod, univ_prod_mulSingle]
  rw [tensorDual, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΨ, dualDistrib_apply]

/-- On the monomial of exponent `ν`, the tensor product of the forms `l j` is the product of the
values of `l j` at the monomials of exponent `ν.curry j`, the parts of `ν` in the blocks. -/
lemma tensorDual_monomial [Fintype σ] (l : ι → Dual R (MvPolynomial σ R)) (ν : ι × σ →₀ ℕ) :
    tensorDual l (monomial ν 1) = ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  simp [← tensorDual_prod_rename, monomial_eq, prod_prod_type]

/-- The value of the tensor product of the forms `l j` at `f` is the sum over the monomials of `f`
of the coefficient times the product of the values of the `l j` at the parts of the monomial. -/
lemma tensorDual_eq_sum [Fintype σ] (l : ι → Dual R (MvPolynomial σ R))
    (f : MvPolynomial (ι × σ) R) :
    tensorDual l f = ∑ ν ∈ f.support, f.coeff ν * ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  simp only [map_eq_sum_coeff_mul (tensorDual l) f, tensorDual_monomial]

/-- If the form in each block is `evalAtOne z`, that is `z` times the evaluation at the identity
matrix, then the tensor product of the forms is `z` to the number of blocks times the evaluation at
the identity matrix in every block. -/
lemma tensorDual_evalAtOne {k : ℕ} {A : Type} [CommRing A] (z : A)
    (f : MvPolynomial (ι × Fin k × Fin k) A) :
    tensorDual (fun _ : ι ↦ evalAtOne z) f = z ^ Fintype.card ι *
      eval (fun v : ι × Fin k × Fin k ↦ vec (1 : Matrix (Fin k) (Fin k) A) v.2) f := by
  rw [tensorDual_eq_sum, eval_eq', mul_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  simp [evalAtOne_apply, eval_monomial, prod_prod_type, prod_mul_distrib, mul_left_comm]

/-- Apply the forms `l i` in all blocks `i ≠ j` of variables; a polynomial in the block `j`
remains. A monomial of exponent `ν` gives the product of the values of the `l i` at its parts
`ν.curry i`, times the monomial of exponent `ν.curry j`. -/
def tensorDualExcept (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (f : MvPolynomial (ι × σ) R) :
    MvPolynomial σ R :=
  ∑ ν ∈ f.support,
    (f.coeff ν * ∏ i ∈ univ.erase j, l i (monomial (ν.curry i) 1)) • monomial (ν.curry j) 1

/-- Applying a form `m` to `tensorDualExcept l j f`, the polynomial left in the block `j` after the
forms `l i` are applied in the other blocks, gives `tensorDual (update l j m) f`: the tensor product
of the forms with `l j` replaced by `m`. -/
lemma map_tensorDualExcept [Fintype σ] (l : ι → Dual R (MvPolynomial σ R)) (j : ι)
    (m : Dual R (MvPolynomial σ R)) (f : MvPolynomial (ι × σ) R) :
    m (tensorDualExcept l j f) = tensorDual (update l j m) f := by
  rw [tensorDual_eq_sum, tensorDualExcept, map_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  have h_rest : ∀ i ∈ univ.erase j, update l j m i = l i :=
    fun i hi ↦ update_of_ne (ne_of_mem_erase hi) m l
  simp +contextual [← prod_erase_mul _ _ (mem_univ j), h_rest, mul_assoc]

/-- Let `f` be a polynomial in blocks of variables indexed by `ι`, and let `tensorDualExcept l j f`
be the polynomial in the block `j` obtained by applying the linear forms `l i` in all blocks
`i ≠ j`. If `z` does not divide its coefficient of `α`, then `α` is the part in the block `j` of a
monomial `ν` whose coefficient in `f` is not divisible by `z` and whose other parts are not killed
by the forms `l i`. -/
lemma exists_of_not_dvd_coeff_tensorDualExcept {l : ι → Dual R (MvPolynomial σ R)} {j : ι}
    {f : MvPolynomial (ι × σ) R} {z : R} {α : σ →₀ ℕ}
    (h_coeff : ¬z ∣ (tensorDualExcept l j f).coeff α) :
    ∃ ν : ι × σ →₀ ℕ, ν.curry j = α ∧ ¬z ∣ f.coeff ν ∧
      ∀ i ≠ j, l i (monomial (ν.curry i) 1) ≠ 0 := by
  classical
  contrapose! h_coeff with h_all
  simp only [tensorDualExcept, coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul]
  refine dvd_sum fun ν _ ↦ ?_
  -- Each summand has `z` as a factor of its coefficient, or a factor `0`.
  by_cases h_part : ν.curry j = α
  · by_cases h_dvd : z ∣ f.coeff ν
    · simpa [h_part] using h_dvd.mul_right _
    · obtain ⟨i, hi, h_zero⟩ := h_all ν h_part h_dvd
      rw [prod_eq_zero (mem_erase.2 ⟨hi, mem_univ i⟩) h_zero]
      simp
  · simp [h_part]

/-- The polynomial in the block `j` that remains of `f` after the forms `l i` are applied in the
blocks `i ≠ j` has at most the degree of `f` in the block `j`. -/
lemma tensorDualExcept_mem_restrictTotalDegree (l : ι → Dual R (MvPolynomial σ R)) (j : ι)
    {f : MvPolynomial (ι × σ) R} {D : ℕ}
    (h_degree : ∀ ν : ι × σ →₀ ℕ, f.coeff ν ≠ 0 → (ν.curry j).degree ≤ D) :
    tensorDualExcept l j f ∈ restrictTotalDegree σ R D := by
  exact Submodule.sum_mem _ fun ν hν ↦ Submodule.smul_mem _ _ <| (mem_restrictTotalDegree ..).2 <|
    (totalDegree_monomial_le _ _).trans (h_degree ν (mem_support_iff.1 hν))

end TensorDual

namespace FrobeniusCycle

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  (T : FrobeniusCycle N W O)

/-! ### Linear forms applied to the substitution -/

/-- The entries of `T.substitutionOperator r ℓ n T.frobGenericMatrix` are polynomials in `N` generic
`k × k` matrices, the copies, one for each letter `j ∈ ℤ/N`. This is the matrix over `O` obtained by
applying to each entry the tensor product of linear forms `l j`, one for each copy. Its rows and
columns are indexed by the monomials of degree `n` in each of `N` groups of `k` variables. -/
def frobContraction (n r ℓ : ℕ) (l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)) :
    Matrix (Exponents N k n) (Exponents N k n) O :=
  (T.substitutionOperator r ℓ n T.frobGenericMatrix).map (tensorDual l)

/-- The matrix `T.frobContraction n r ℓ l`, indexed by the monomials of degree `n` in each of `N`
groups of `k` variables (`Exponents N k n`), arises from the substitution of `N` generic `k × k`
matrices by applying a linear form `l j` in the entries of the `j`-th one. If each form is `z` times
the evaluation at the identity matrix (`evalAtOne z`), it is the scalar matrix `z ^ N`. -/
lemma frobContraction_evalAtOne (r ℓ : ℕ) (z : O) :
    T.frobContraction (k := k) n r ℓ (fun _ : ZMod N ↦ evalAtOne z) =
      z ^ N • (1 : Matrix (Exponents N k n) (Exponents N k n) O) := by
  -- At the identity matrices `substitutionOperator` is `1`.
  let ev : MvPolynomial (ZMod N × Fin k × Fin k) O →+* O :=
    eval fun v : ZMod N × Fin k × Fin k ↦ vec (1 : Matrix (Fin k) (Fin k) O) v.2
  have h_factor (s : ZMod N) (d : ℕ) : (T.frobGenericMatrix s d).map ev = 1 :=
    Matrix.ext fun b c ↦ by simp [ev, one_apply, T.prime.ne_zero, eq_comm]
  have h_one : (T.substitutionOperator (k := k) r ℓ n T.frobGenericMatrix).map ev = 1 := by
    -- `substitutionOperator_map_eq_conj` at `g = 1` moves `ev` into the factors.
    simp [T.substitutionOperator_map_eq_conj ev (one_mem _), h_factor, substitutionOperator_one]
  ext β β'
  simp [frobContraction, tensorDual_evalAtOne, ← h_one, ev]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `T` be a Frobenius cycle, with ring maps `T.embedding j : W →+* O` for the letters
`j ∈ ℤ/N`, and let `ρ(g) = T.letterRep n g` be the matrix of `g ∈ GL_k(W)` on polynomials of degree
`n` in each of `N` groups of `k` variables. For a family `ψ` of factors,
`S(ψ) = T.substitutionOperator r ℓ n ψ` is a matrix of the same size; here its entries are
polynomials in `N` generic matrices `X_j`. Write `l(S)` for `S.map (tensorDual l)`, the matrix over
`O` obtained by applying the linear form `l j` in the entries of `X_j` for every `j`. Let `g` be
block diagonal with blocks of sizes `r` and `k - r`, and let `m j` be `l j` composed with
`X ↦ g⁻¹ X g` through `T.embedding j` (`conjSubst`). Then `ρ(g) m(S(ψ₁)) = l(S(ψ_g)) ρ(g)`. Here
`ψ₁ = T.frobGenericMatrix` consists of the entrywise powers `P ^ d` of the `X_j`, so that
`m(S(ψ₁)) = T.frobContraction n r ℓ m`, and `ψ_g = T.conjFrobGenericMatrix g` is the same family
with the powers taken in the basis given by `g`. -/
lemma letterRep_mul_frobContraction {r ℓ : ℕ} {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r))
    {l m : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hm : ∀ (j : ZMod N) (ψ : MvPolynomial (Fin k × Fin k) O),
      m j ψ = l j (conjSubst (T.embedding j) g ψ)) :
    T.letterRep n g * T.frobContraction n r ℓ m =
      (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g)).map (tensorDual l) *
        T.letterRep n g := by
  -- Move the conjugation by `g` from the forms to the generic matrices.
  let conj :
      MvPolynomial (ZMod N × Fin k × Fin k) O →ₐ[O] MvPolynomial (ZMod N × Fin k × Fin k) O :=
    aeval fun v : ZMod N × Fin k × Fin k ↦
      rename (fun u : Fin k × Fin k ↦ (v.1, u)) (conjSubst (T.embedding v.1) g (X v.2))
  have h_monomial (ν : ZMod N × Fin k × Fin k →₀ ℕ) : conj (monomial ν 1) = ∏ j : ZMod N,
      rename (fun u : Fin k × Fin k ↦ (j, u))
        (conjSubst (T.embedding j) g (monomial (ν.curry j) 1)) := by
    simp [conj, monomial_eq, prod_prod_type]
  have h_forms : tensorDual m = tensorDual l ∘ₗ conj.toLinearMap :=
    linearMap_ext fun ν ↦ LinearMap.ext_ring <| by
      simp [tensorDual_monomial, h_monomial, tensorDual_prod_rename, hm]
  let T' : FrobeniusCycle N W (MvPolynomial (ZMod N × Fin k × Fin k) O) := T.map C
  have h_entry (s : ZMod N) (b c : Fin k) :
      conj (X (s, b, c)) = T'.letterConj g⁻¹ s (of fun b' c' : Fin k ↦ X (s, b', c')) b c := by
    simp [T', conj, letterConj, conjSubst, linSubst, ← C_mul', map, mul_apply, mul_assoc,
      mul_comm (X _), sum_prod_type, mul_sum]
  have h_frame : (fun (s : ZMod N) (d : ℕ) ↦
      T'.letterConj g s ((T.frobGenericMatrix s d).map conj.toRingHom)) =
        T.conjFrobGenericMatrix g := by
    funext s d
    simp only [conjFrobGenericMatrix]
    congr 1 with b c : 1
    simp [h_entry, T']
  -- After `conj`, the operator is a conjugate of the operator `F` in the frame `g`.
  set F := T.substitutionOperator (k := k) r ℓ n (T.conjFrobGenericMatrix g)
  have h_op : (T.substitutionOperator r ℓ n T.frobGenericMatrix).map conj.toRingHom =
      (T.letterRep n g⁻¹).map C * F * (T.letterRep n g).map C := by
    rw [← substitutionOperator_frobeniusCycle_map T C, substitutionOperator_map_eq_conj _ _ hg,
      h_frame, letterRep_map, letterRep_map, substitutionOperator_frobeniusCycle_map]
  have h_contraction : T.frobContraction n r ℓ m =
      T.letterRep n g⁻¹ * F.map (tensorDual l) * T.letterRep n g := by
    rw [← map_C_mul_mul_C, ← h_op, frobContraction, h_forms, Matrix.map_map, LinearMap.coe_comp,
      AlgHom.coe_toLinearMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h_contraction, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-! ### One copy at a time -/

/-- The substitution in the frame `g`, that is `T.substitutionOperator` at the factors
`T.conjFrobGenericMatrix g`, is a matrix of polynomials in `N` generic matrices, the copies. It is
applied to the translate `T.letterRep n g *ᵥ h`, and the linear forms `l i` are applied in all
copies `i ≠ j`. The result is a vector, indexed by `β`, of polynomials in the entries of the copy
`j`. -/
def contractOtherCopies (r ℓ : ℕ) (l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O))
    (j : ZMod N) (g : GL (Fin k) W) (h : Exponents N k n → O) (β : Exponents N k n) :
    MvPolynomial (Fin k × Fin k) O :=
  ∑ γ : Exponents N k n, (T.letterRep n g *ᵥ h) γ •
    tensorDualExcept l j (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g) β γ)

/-- Let `g` be block diagonal with blocks of sizes `r` and `k - r`, and let each `l i` be invariant
under `X ↦ g⁻¹ X g` through `T.embedding i` (`conjSubst`). Then a form `m` applied to the entries of
`T.contractOtherCopies r ℓ l j g h` gives the translate by `g` of `T.frobContraction n r ℓ l' *ᵥ h`,
where `l'` is `l` with `l j` replaced by `m` composed with the conjugation. -/
lemma map_contractOtherCopies {r ℓ : ℕ} {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    {j : ZMod N} {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r))
    (hl : ∀ (i : ZMod N) (ψ : MvPolynomial (Fin k × Fin k) O),
      l i (conjSubst (T.embedding i) g ψ) = l i ψ)
    (m : Dual O (MvPolynomial (Fin k × Fin k) O)) (h : Exponents N k n → O) (β : Exponents N k n) :
    m (T.contractOtherCopies r ℓ l j g h β) =
      (T.letterRep n g *ᵥ T.frobContraction n r ℓ
        (update l j (m ∘ₗ (conjSubst (T.embedding j) g).toLinearMap)) *ᵥ h) β := by
  have h_update (i : ZMod N) (ψ : MvPolynomial (Fin k × Fin k) O) :
      update l j (m ∘ₗ (conjSubst (T.embedding j) g).toLinearMap) i ψ =
        update l j m i (conjSubst (T.embedding i) g ψ) := by
    obtain rfl | hi := eq_or_ne i j <;> simp [*]
  calc m (T.contractOtherCopies r ℓ l j g h β)
      = ∑ γ : Exponents N k n, (T.letterRep n g *ᵥ h) γ * tensorDual (update l j m)
          (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g) β γ) := by
        simp only [contractOtherCopies, map_sum, map_smul, map_tensorDualExcept, smul_eq_mul]
    _ = ((T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g)).map
          (tensorDual (update l j m)) *ᵥ T.letterRep n g *ᵥ h) β := by
        simp only [mulVec, dotProduct, Matrix.map_apply, mul_comm]
    _ = _ := by rw [mulVec_mulVec, mulVec_mulVec, T.letterRep_mul_frobContraction hg h_update]

/-- The entries of `T.contractOtherCopies r ℓ l j 1 h` are the polynomials in the `j`-th generic
matrix that are left when the forms `l i` are applied in the others. A form `m` applied to them
gives `T.frobContraction`, with `m` at the place `j` and `l i` at the others, applied to `h`. -/
lemma map_contractOtherCopies_one {r ℓ : ℕ} {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    {j : ZMod N} (m : Dual O (MvPolynomial (Fin k × Fin k) O)) (h : Exponents N k n → O)
    (β : Exponents N k n) :
    m (T.contractOtherCopies r ℓ l j 1 h β) = (T.frobContraction n r ℓ (update l j m) *ᵥ h) β := by
  simp [contractOtherCopies, conjFrobGenericMatrix_one, frobContraction, mulVec_apply, dotProduct,
    map_tensorDualExcept, one_apply, mul_comm]

/-- Change of basis. Let `F_g = T.contractOtherCopies r ℓ l j g h` be the vector of polynomials in
one generic matrix `X` that arises by substituting `N` generic matrices, in the basis given by `g`,
in the translate of `h` by `g`, and applying the linear forms `l i` in all of them but the `j`-th.
Let `g` be block diagonal with blocks of sizes `r` and `k - r`, and let each `l i` be invariant
under `X ↦ g⁻¹ X g` through `T.embedding i` (`conjSubst`). Then `F_1(g⁻¹ X g)`, with the conjugation
through `T.embedding j`, is the translate of `F_g(X)` by `g⁻¹`. -/
lemma conjSubst_contractOtherCopies_one {r ℓ : ℕ}
    {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)} {j : ZMod N} {g : GL (Fin k) W}
    (hg : g ∈ levi W (twoBlock k r))
    (hl : ∀ (i : ZMod N) (ψ : MvPolynomial (Fin k × Fin k) O),
      l i (conjSubst (T.embedding i) g ψ) = l i ψ)
    (h : Exponents N k n → O) (γ : Exponents N k n) :
    conjSubst (T.embedding j) g (T.contractOtherCopies r ℓ l j 1 h γ) =
      ∑ β : Exponents N k n, T.letterRep n g⁻¹ γ β • T.contractOtherCopies r ℓ l j g h β := by
  ext α
  let v : Exponents N k n → O := T.frobContraction n r ℓ
    (update l j (lcoeff O α ∘ₗ (conjSubst (T.embedding j) g).toLinearMap)) *ᵥ h
  have h_frame (β : Exponents N k n) :
      (T.contractOtherCopies r ℓ l j g h β).coeff α = (T.letterRep n g *ᵥ v) β :=
    T.map_contractOtherCopies hg hl (lcoeff O α) h β
  calc (conjSubst (T.embedding j) g (T.contractOtherCopies r ℓ l j 1 h γ)).coeff α
      = v γ := T.map_contractOtherCopies_one
        (lcoeff O α ∘ₗ (conjSubst (T.embedding j) g).toLinearMap) h γ
    _ = (T.letterRep n g⁻¹ *ᵥ T.letterRep n g *ᵥ v) γ := by simp [mulVec_mulVec, ← map_mul]
    _ = (∑ β : Exponents N k n,
          T.letterRep n g⁻¹ γ β • T.contractOtherCopies r ℓ l j g h β).coeff α := by
      simp [mulVec_apply, dotProduct, MvPolynomial.coeff_sum, h_frame]

/-- Each polynomial `T.contractOtherCopies r ℓ l j 1 h β`, which is left in the `j`-th generic
matrix when the forms `l i` are applied in the others, has total degree at most
`N n k (ℓ + 2) P ^ ℓ`. -/
lemma contractOtherCopies_one_mem_restrictTotalDegree {r ℓ : ℕ}
    {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)} {j : ZMod N} (h : Exponents N k n → O)
    (β : Exponents N k n) :
    T.contractOtherCopies r ℓ l j 1 h β ∈
      restrictTotalDegree (Fin k × Fin k) O (N * n * k * (ℓ + 2) * T.P ^ ℓ) := by
  rw [contractOtherCopies, conjFrobGenericMatrix_one]
  exact Submodule.sum_mem _ fun γ _ ↦ Submodule.smul_mem _ _ <|
    tensorDualExcept_mem_restrictTotalDegree l j fun _ hν ↦
      T.degree_le_of_coeff_substitutionOperator hν j

/-- Weight and defect in one copy. Let `T` be a Frobenius cycle (`P = T.P`, `w = T.sqrtPrime`,
`w ^ 2 = p`) from a local ring `W` to a domain
`O` of characteristic `0` in which `p` is not a unit. Let `r = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ` and
`ℓ ≤ N`. Let each linear form `l i` be invariant under conjugation, through `T.embedding i`, by the
Levi subgroup of the blocks of sizes `r` and `k - r`. Let `β` be a monomial of degree `n` in each
letter. The polynomial `T.contractOtherCopies r ℓ l j g h β` in one generic matrix is the entry `β`
of the vector obtained from `T.letterRep n g *ᵥ h` by substituting the `N` generic matrices
conjugated by `g` and applying the `l i` in all of them but the `j`-th. Let its coefficient of `α`
not be divisible by `w ^ c`. Then the row weight of `α` (its degree in the row `r` minus its degree
in the row `a`), divided by `P ^ ℓ`, is within `defectThreshold k c = 3 k c` of the defect of `β` at
the letter `j + ℓ`. The defect is a weighted sum over all letters of the degrees of `β` in the
variables `a` and `r`, with the real weights `T.defectWeight (j + ℓ) a r`; `exponentOf β` is `β` as
one exponent vector. -/
lemma abs_weight_div_sub_defect_le [IsDomain O] [CharZero O] {a r : Fin k} {ℓ c : ℕ}
    (hp : ¬IsUnit (T.p : O)) (ha : a + 1 = r.val) (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ)
    (hℓ : ℓ ≤ N) {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hl : ∀ i : ZMod N, ∀ u ∈ levi W (twoBlock k r), ∀ ψ : MvPolynomial (Fin k × Fin k) O,
      l i (conjSubst (T.embedding i) u ψ) = l i ψ)
    {j : ZMod N} {g : GL (Fin k) W} {h : Exponents N k n → O} {β : Exponents N k n}
    {α : Fin k × Fin k →₀ ℕ}
    (h_coeff : ¬T.sqrtPrime ^ c ∣ (T.contractOtherCopies r ℓ l j g h β).coeff α) :
    |(α.weight (fun v : Fin k × Fin k ↦ rootVector a r v.1) : ℤ) / (T.P : ℝ) ^ ℓ -
      (exponentOf β).weight (T.defectWeight (j + ℓ) a r)| ≤ defectThreshold k c := by
  -- Some monomial `ν` in all copies, with the part `α` in the copy `j`, has a coefficient that is
  -- not divisible by `w ^ c`, and for `i ≠ j` no `l i` kills its part in the copy `i`.
  obtain ⟨γ, hγ⟩ : ∃ γ : Exponents N k n, ¬T.sqrtPrime ^ c ∣ (tensorDualExcept l j
      (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g) β γ)).coeff α := by
    contrapose! h_coeff with h_all
    simpa [contractOtherCopies, coeff_sum] using dvd_sum fun γ _ ↦ (h_all γ).mul_left _
  obtain ⟨ν, rfl, hν, h_ne_zero⟩ : ∃ ν : ZMod N × Fin k × Fin k →₀ ℕ, ν.curry j = α ∧
      ¬T.sqrtPrime ^ c ∣ (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g) β γ).coeff ν ∧
      ∀ i ≠ j, l i (monomial (ν.curry i) 1) ≠ 0 := exists_of_not_dvd_coeff_tensorDualExcept hγ
  -- An invariant form kills the monomials whose row and column weights differ, so the copies
  -- `i ≠ j` contribute nothing to the weight of `ν`.
  have h_balanced (i : ZMod N) (hi : i ∈ univ.erase j) :
      (ν.curry i).weight (fun v : Fin k × Fin k ↦ rootVector a r v.1) =
        (ν.curry i).weight (fun v : Fin k × Fin k ↦ rootVector a r v.2) := by
    by_contra h_ne
    exact h_ne_zero i (ne_of_mem_erase hi) (apply_monomial_eq_zero_of_weight_ne (twoBlock k r)
      (T.embedding i) T.prime.pos hp (rootVector a r) (hl i) h_ne)
  have h_weight : T.copyWeight ℓ a r j ν =
      ((ν.curry j).weight (fun v : Fin k × Fin k ↦ rootVector a r v.1) : ℤ) / T.P ^ ℓ := by
    rw [copyWeight,
      Finset.sum_eq_zero fun i hi ↦ by rw [h_balanced i hi, sub_self, mul_zero], add_zero]
  rw [← h_weight, abs_sub_comm]
  exact T.abs_defect_sub_copyWeight_le ha j h_size hℓ g hν

/-- Let `T` be a Frobenius cycle from a local ring `W` to a domain `O` of characteristic `0` in
which `p` is not a unit. Let `r = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ` and `ℓ ≤ N`. Let each linear form
`l i` be invariant under conjugation, through `T.embedding i`, by the Levi subgroup of the blocks of
sizes `r` and `k - r`. Let `β` be a monomial of degree `n` in each letter. The polynomial
`T.contractOtherCopies r ℓ l j g h β` in one generic matrix is the entry `β` of the vector obtained
from `T.letterRep n g *ᵥ h` by substituting the `N` generic matrices conjugated by `g` and applying
the `l i` in all of them but the `j`-th. Let its coefficient of `α` not be divisible by `w ^ c`, and
put `c* = 3 k c`. The row weight of `α` is its degree in the row `r` minus its degree in the row
`a`, and the defect of `β` at the letter `j + ℓ` is its weighted degree for the weights
`T.defectWeight (j + ℓ) a r`. If the defect is above `3 c*`, then the row weight is above
`2 c* P ^ ℓ`; if the row weight is above `2 c* P ^ ℓ`, then the defect is above `c*`. -/
lemma lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies [IsDomain O] [CharZero O]
    {a r : Fin k} {ℓ c : ℕ} (hp : ¬IsUnit (T.p : O))
    (ha : a + 1 = r.val) (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ : ℓ ≤ N)
    {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hl : ∀ i : ZMod N, ∀ u ∈ levi W (twoBlock k r), ∀ ψ : MvPolynomial (Fin k × Fin k) O,
      l i (conjSubst (T.embedding i) u ψ) = l i ψ)
    {j : ZMod N} {g : GL (Fin k) W} {h : Exponents N k n → O} {β : Exponents N k n}
    {α : Fin k × Fin k →₀ ℕ}
    (h_coeff : ¬T.sqrtPrime ^ c ∣ (T.contractOtherCopies r ℓ l j g h β).coeff α) :
    (3 * defectThreshold k c < (exponentOf β).weight (T.defectWeight (j + ℓ) a r) →
      2 * defectThreshold k c * (T.P : ℤ) ^ ℓ <
        α.weight (fun v : Fin k × Fin k ↦ rootVector a r v.1)) ∧
    (2 * defectThreshold k c * (T.P : ℤ) ^ ℓ <
        α.weight (fun v : Fin k × Fin k ↦ rootVector a r v.1) →
      defectThreshold k c < (exponentOf β).weight (T.defectWeight (j + ℓ) a r)) := by
  set wt : ℤ := α.weight fun v : Fin k × Fin k ↦ rootVector a r v.1
  have h_bad_iff : 2 * defectThreshold k c * (T.P : ℤ) ^ ℓ < wt ↔
      2 * defectThreshold k c < wt / (T.P : ℝ) ^ ℓ := by
    rw [lt_div_iff₀ (pow_pos (zero_lt_one.trans T.one_lt_P) ℓ)]
    norm_cast
  obtain ⟨h_lower, h_upper⟩ :=
    abs_le.1 (T.abs_weight_div_sub_defect_le hp ha h_size hℓ hl h_coeff)
  rw [h_bad_iff]
  constructor <;> intro <;> linarith

/-! ### The averaging map -/

/-- The map `Av_J`: the substitution `T.substitutionOperator` at generic matrices, one for each
letter, is applied, then the forms `I j` (averages, in the applications) in the copies `j ∈ J` and
`p ^ c₀` times the evaluation at the identity matrix in the other copies,
`c₀ = T.multinomialExponent k`. -/
def partialAverage (n r ℓ : ℕ) (I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O))
    (J : Finset (ZMod N)) : Matrix (Exponents N k n) (Exponents N k n) O :=
  T.frobContraction n r ℓ
    (J.piecewise I fun _ : ZMod N ↦ evalAtOne ((T.p : O) ^ T.multinomialExponent k))

/-- With no average, the map `Av_∅` is `p ^ (N c₀)` times the identity, where
`c₀ = T.multinomialExponent k`. -/
lemma partialAverage_empty {ℓ : ℕ} (r : ℕ) (I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)) :
    T.partialAverage n r ℓ I ∅ = (T.p : O) ^ (N * T.multinomialExponent k) • 1 := by
  rw [partialAverage, piecewise_empty, frobContraction_evalAtOne, ← pow_mul, mul_comm]

/-- Let `T` be a Frobenius cycle over a domain `O` of characteristic `0` in which `p` is not a unit.
Let `r = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ` and `ℓ ≤ N`, and put `c* = 3 k c`. Let the `I j` be
averages; they are linear forms on polynomials in a generic matrix, invariant under the Levi
subgroup of the blocks of sizes `r` and `k - r`, that vanish on the monomials of row weight above
`2 c* P ^ ℓ`. Let `Av = T.partialAverage n r ℓ I univ` be the matrix obtained from the substitution
of `N` generic matrices by applying `I j` in the `j`-th one for every `j`. Then for every
coefficient vector `h`, `w ^ c` divides the coefficient in each Levi translate of `Av h` of each
monomial with defect above `3 c*` at some letter; the defect is the weighted degree for
`T.defectWeight`. -/
lemma partialAverage_univ_mulVec_mem_defectConditions [IsDomain O] [CharZero O] {a r : Fin k}
    {ℓ c : ℕ} (hp : ¬IsUnit (T.p : O)) (ha : a + 1 = r.val)
    (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ : ℓ ≤ N) {D : ℕ}
    {I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hI : ∀ j : ZMod N, IsAverage (twoBlock k r) (T.embedding j) (rootVector a r)
      (2 * defectThreshold k c * T.P ^ ℓ) ((T.p : O) ^ T.multinomialExponent k) D (I j))
    (h : Exponents N k n → O) :
    T.partialAverage n r ℓ I univ *ᵥ h ∈
      T.defectConditions n a r (span {T.sqrtPrime ^ c}) (3 * defectThreshold k c) := by
  rintro g hg β ⟨i, h_defect⟩
  obtain ⟨j, rfl⟩ : ∃ j : ZMod N, j + ℓ = i := ⟨i - ℓ, sub_add_cancel i ℓ⟩
  -- The translate by `g` is `I j` applied to the polynomial that remains in the copy `j`.
  have h_invariant : I j ∘ₗ (conjSubst (T.embedding j) g).toLinearMap = I j :=
    LinearMap.ext ((hI j).map_conjSubst g hg)
  have h_value : (T.letterRep n g *ᵥ T.partialAverage n r ℓ I univ *ᵥ h) β =
      I j (T.contractOtherCopies r ℓ I j g h β) := by
    rw [T.map_contractOtherCopies hg fun i ↦ (hI i).map_conjSubst g hg, h_invariant, update_eq_self,
      partialAverage, piecewise_univ]
  rw [mem_span_singleton, h_value]
  -- Modulo `w ^ c` this polynomial has only bad monomials, on which `I j` vanishes.
  refine dvd_map_of_forall_monomial fun α h_coeff ↦ (hI j).map_monomial_eq_zero α ?_
  exact (T.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies hp ha h_size hℓ
    (fun i ↦ (hI i).map_conjSubst) h_coeff).1 h_defect

/-- Let `T` be a Frobenius cycle over a valuation domain `O` of characteristic `0` in which `p` is
not a unit. Let `r = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ` and `ℓ ≤ N`, and put `c* = 3 k c` and
`c₀ = T.multinomialExponent k`. Let the `I j` be averages up to the degree `N n k (ℓ + 2) P ^ ℓ`,
whose bad monomials are those of row weight above `2 c* P ^ ℓ`. The matrix
`Av_J = T.partialAverage n r ℓ I J` arises from the substitution of `N` generic matrices by applying
`I i` in the `i`-th one for `i ∈ J`, and `p ^ c₀` times the evaluation at `1` for `i ∉ J`. Let the
weights `b` define a pairing `⟨h, h'⟩ = ∑_β h'_β b_β h_β` that makes the matrices of `g` and `gᵀ`
adjoint, with `b b' = p ^ (N c₀)`. Let `h' ∈ T.allEdgesForms k n r`: it is `w ^ (-m) Δ f` for a
vector `f` over `O` with `w ^ (-m) Δ g f` integral for all `g ∈ GL_k(W)`, where
`Δ = T.depthScaling k n r` is a diagonal matrix of powers of `w`. Then
`⟨Av_{J ∪ {j}} h, h'⟩ ≡ ⟨Av_J h, h'⟩` modulo `w ^ c` for `j ∉ J`. -/
lemma pow_dvd_pairing_partialAverage_insert_sub [IsDomain O] [CharZero O] {a r : Fin k} {ℓ c : ℕ}
    [ValuationRing O] (hp : ¬IsUnit (T.p : O))
    (ha : a + 1 = r.val) (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ : ℓ ≤ N)
    {I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hI : ∀ j : ZMod N, IsAverage (twoBlock k r) (T.embedding j) (rootVector a r)
      (2 * defectThreshold k c * T.P ^ ℓ) ((T.p : O) ^ T.multinomialExponent k)
      (N * n * k * (ℓ + 2) * T.P ^ ℓ) (I j))
    {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') {J : Finset (ZMod N)} {j : ZMod N}
    (hj : j ∉ J) (h : Exponents N k n → O) {h' : Exponents N k n → O}
    (hh' : h' ∈ T.allEdgesForms k n r) :
    T.sqrtPrime ^ c ∣ h' ⬝ᵥ (b * T.partialAverage n r ℓ I (insert j J) *ᵥ h) -
      h' ⬝ᵥ (b * T.partialAverage n r ℓ I J *ᵥ h) := by
  -- The difference is `(I j - ev) ψ` for the pairing `ψ` of `h'` with the polynomials that remain
  -- in the copy `j`. It is enough to show that the bad monomials of the conjugates of `ψ` have
  -- coefficients divisible by `w ^ c`.
  let ev : Dual O (MvPolynomial (Fin k × Fin k) O) :=
    evalAtOne ((T.p : O) ^ T.multinomialExponent k)
  let l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O) := J.piecewise I fun _ ↦ ev
  have hl (i : ZMod N) (u : GL (Fin k) W) (hu : u ∈ levi W (twoBlock k r))
      (φ : MvPolynomial (Fin k × Fin k) O) : l i (conjSubst (T.embedding i) u φ) = l i φ := by
    by_cases hi : i ∈ J <;> simp [l, ev, hi, (hI i).map_conjSubst u hu, evalAtOne_conjSubst]
  let ψ : MvPolynomial (Fin k × Fin k) O :=
    ∑ β : Exponents N k n, (h' β * b β) • T.contractOtherCopies r ℓ l j 1 h β
  have hψ (m : Dual O (MvPolynomial (Fin k × Fin k) O)) :
      m ψ = h' ⬝ᵥ (b * T.frobContraction n r ℓ (update l j m) *ᵥ h) := by
    simp [ψ, T.map_contractOtherCopies_one, dotProduct, mul_assoc]
  have h_degree : ψ.totalDegree ≤ N * n * k * (ℓ + 2) * T.P ^ ℓ := (mem_restrictTotalDegree ..).1 <|
    sum_mem fun β _ ↦ Submodule.smul_mem _ _ (T.contractOtherCopies_one_mem_restrictTotalDegree h β)
  have h_update_ev : update l j ev = l :=
    update_eq_self_iff.2 (piecewise_eq_of_notMem J I (fun _ ↦ ev) hj).symm
  suffices h_mem : I j ψ - ev ψ ∈ span {T.sqrtPrime ^ c} by
    rwa [hψ, hψ, h_update_ev, mem_span_singleton, ← piecewise_insert] at h_mem
  refine (hI j).sub_evalAtOne_mem (span {T.sqrtPrime ^ c}) ψ h_degree fun g hg α h_bad ↦ ?_
  -- The coefficient of `α` in the conjugate of `ψ` is a combination of the pairings of `h'` with
  -- the translates by `g⁻¹` of the monomials `β`. The scalars are coefficients of
  -- `contractOtherCopies` in the frame `g`.
  have h_coeff : (conjSubst (T.embedding j) g ψ).coeff α = ∑ β : Exponents N k n,
      (T.contractOtherCopies r ℓ l j g h β).coeff α *
        h' ⬝ᵥ (b * T.letterRep n g⁻¹ *ᵥ Pi.single β 1) := by
    simp only [ψ, map_sum, map_smul, T.conjSubst_contractOtherCopies_one hg fun i ↦ hl i g hg,
      coeff_sum, coeff_smul, smul_eq_mul, mulVec_single_one, dotProduct, Pi.mul_apply, col_apply,
      mul_sum]
    exact sum_comm.trans (sum_congr rfl fun β _ ↦ sum_congr rfl fun γ _ ↦ by ring)
  rw [mem_span_singleton, h_coeff]
  refine dvd_sum fun β _ ↦ ?_
  by_cases h_dvd : T.sqrtPrime ^ c ∣ (T.contractOtherCopies r ℓ l j g h β).coeff α
  · exact h_dvd.mul_right _
  · -- As `α` is bad, the defect of `β` is large, so the pairing is divisible by `w ^ c`.
    have h_defect : defectThreshold k c < (exponentOf β).weight (T.defectWeight (j + ℓ) a r) :=
      (T.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies hp ha h_size hℓ hl
        h_dvd).2 h_bad
    have h_lt : a < r := Fin.lt_def.2 (by lia)
    exact (hb.pow_dvd_pairing_letterRep T h_lt hh' (inv_mem hg) h_defect).mul_left _

/-- The averaging map. Let `T` be a Frobenius cycle (`P = T.P`, `w = T.sqrtPrime`, `w ^ 2 = p`)
over a valuation domain `O` of characteristic
`0` in which `p` is not a unit. Vectors are coefficient vectors of polynomials of degree `n` in each
of `N` groups of `k` variables, on which `GL_k(W)` acts by `T.letterRep n`. Let `r = a + 1`,
`N = 2 ℓ` and `N k (ℓ + 2) n + n + k < P ^ ℓ`. Put `c* = 3 k c` and
`c₀ = T.multinomialExponent k = k² log_p P^N`. Let the weights `b` define a pairing
`⟨h, h'⟩ = ∑_β h'_β b_β h_β` that makes the matrices of `g` and `gᵀ` adjoint, with
`b b' = p ^ (N c₀)`. For every `c` there is a matrix `Av` with two properties.
* For all `h` and all `g` in the Levi subgroup of the blocks of sizes `r` and `k - r`, `w ^ c`
  divides the coefficient in `g Av h` of each monomial with defect above `3 c*` at some letter `i`;
  the defect is the weighted degree for the weights `T.defectWeight i a r`.
* `⟨Av h, h'⟩ ≡ p ^ (N c₀) ⟨h, h'⟩` modulo `w ^ c` for all `h` and all
  `h' ∈ T.allEdgesForms k n r`. -/
theorem exists_average_mem_defectConditions_and_dvd_sub [IsDomain O] [CharZero O] {a r : Fin k}
    [ValuationRing O] (hp : ¬IsUnit (T.p : O)) (ha : a + 1 = r.val) {ℓ : ℕ}
    (hℓ : ℓ + ℓ = N) (h_size : N * k * (ℓ + 2) * n + n + k < T.P ^ ℓ)
    {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') (c : ℕ) :
    ∃ Av : Matrix (Exponents N k n) (Exponents N k n) O,
      (∀ h : Exponents N k n → O,
        Av *ᵥ h ∈ T.defectConditions n a r (span {T.sqrtPrime ^ c}) (3 * defectThreshold k c)) ∧
      ∀ (h : Exponents N k n → O), ∀ h' ∈ T.allEdgesForms k n r,
        T.sqrtPrime ^ c ∣ h' ⬝ᵥ (b * Av *ᵥ h) -
          (T.p : O) ^ (N * T.multinomialExponent k) * h' ⬝ᵥ (b * h) := by
  obtain ⟨h_small, hℓ_le⟩ : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ ∧ ℓ ≤ N := by lia
  -- `D` bounds the degree in one copy; it is small against `P ^ N`, so the averages exist.
  let D : ℕ := N * n * k * (ℓ + 2) * T.P ^ ℓ
  have hD : D + k < T.P ^ N :=
    calc D + k < D + T.P ^ ℓ := by lia
      _ = (N * k * (ℓ + 2) * n + 1) * T.P ^ ℓ := by ring
      _ ≤ T.P ^ ℓ * T.P ^ ℓ := Nat.mul_le_mul_right _ (by lia)
      _ = T.P ^ N := by rw [← pow_add, hℓ]
  have hD_pow : D < T.p ^ (T.frobExp * N) := by
    simpa only [pow_mul] using (Nat.le_add_right D k).trans_lt hD
  have h_exists (j : ZMod N) : ∃ I : Dual O (MvPolynomial (Fin k × Fin k) O),
      IsAverage (twoBlock k r) (T.embedding j) (rootVector a r) (2 * defectThreshold k c * T.P ^ ℓ)
        ((T.p : O) ^ T.multinomialExponent k) D I :=
    exists_isAverage (twoBlock k r) (T.embedding j) T.prime hp (T.frobExp * N) hD_pow
      (hD.le.trans_eq T.card_residueField.symm) _ _
  choose I hI using h_exists
  refine ⟨T.partialAverage n r ℓ I univ,
    T.partialAverage_univ_mulVec_mem_defectConditions hp ha h_small hℓ_le hI, fun h h' hh' ↦ ?_⟩
  -- Add the differences along a chain of subsets that starts at `∅`.
  have h_chain (J : Finset (ZMod N)) :
      T.sqrtPrime ^ c ∣ h' ⬝ᵥ (b * T.partialAverage n r ℓ I J *ᵥ h) -
        (T.p : O) ^ (N * T.multinomialExponent k) * h' ⬝ᵥ (b * h) := by
    induction J using Finset.induction_on with
    | empty => simp [partialAverage_empty, smul_mulVec]
    | insert j J hj ih =>
      simpa only [sub_add_sub_cancel] using dvd_add
        (T.pow_dvd_pairing_partialAverage_insert_sub hp ha h_small hℓ_le hI hb hj h hh') ih
  exact h_chain univ

end FrobeniusCycle

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.DefectCount
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The dimension of the forms of bounded defect

Let `T` be a Frobenius cycle (`New.FrobeniusCycle`) over a field `K` of characteristic `p`, with
`P = T.P` and `q = T.q = P ^ N`. Exponents are indexed by `(b, s) ∈ Fin k × ZMod N`, and `s` is
called the letter. The defect of an exponent `β` at the letter `i` along the root `(a, a')` is the
linear form `∑ x, T.defectWeight i a a' x * β x`. Pieri's inequalities say that the defects along
the simple roots `(b, b + 1)` are at most `0`.

The forms whose translates by a Levi subgroup with two blocks have bounded defect along the root
between the blocks are counted by flags and lattice points. One substitutes `x ^ m` for the
variables, `m` a power of `q`, and multiplies by one monomial for each class of exponents modulo
`m`. Give the variable `(b, s)` the height `b` for even `s` and `-b` for odd `s`. Among the terms of
all translates of the resulting polynomial by the Levi subgroup, one of least height has defect at
most `0` along the other simple roots, and it occurs in the translate by a representative of a flag,
that is, of a coset of the lower Iwahori subgroup. A shift by an integral vector moves its exponent,
divided by `m`, into the cone of Pieri's inequalities. As `m` grows, the count of these exponents
becomes the volume of the cone cut by a slab, and the share of the cone in a slab is the inverse of
the number of all flags.

## Main definitions and results

* `New.FrobeniusCycle.defectCone`: the real vectors of bounded defect along the simple roots.
* `New.powerPacking`: a family of forms in the `m`-th powers of the variables, packed into one
  polynomial.
* `New.FrobeniusCycle.exists_finrank_defectConditions_le_volume`: the dimension of the forms of
  bounded defect is at most a number of flags times the volume of the part of a slab in which
  Pieri's inequalities hold.
* `New.FrobeniusCycle.index_mul_finrank_defectConditions_le`: in large degree, the parahoric index
  times the dimension of the forms of bounded defect is at most `1 + θ` times the number of
  exponents.

Notions from other files:
* `New.parahoric`: The parahoric subgroup of a labelling τ: matrices in GL_k(W), W local, whose
  (i,j) entry lies in the maximal ideal whenever τ(i) < τ(j).
* `New.FrobeniusCycle.defectConditions`: The forms F such that, for every g block diagonal with
  blocks of sizes a', k − a' and every β of defect above h along (a, a') at some letter, the
  coefficient of g·F at β lies in a given ideal I. In this file I = ⊥.
* `levi W (twoBlock k r)`: The block diagonal matrices with blocks r and k − r.
* `degreeSlab k D`: The real vectors β ≥ 0 whose degree ∑_b β(b,s) in each letter s lies in [D
  s − 1, D s].

## Notation

In the count, `m = q ^ j` is a power of `q`. As matrices act transposed, the lower Iwahori subgroup
is used.

## Relation to the literature

Volumes of interlacing regions, Frobenius amplification and counting by leading terms along flags
are known in the literature. Related work: Forrester–Zhang, Corank-1 projections and the randomised
Horn problem, 2021 (after Dixon, 1905; Anderson, 1991); Bombieri, Counting points on curves over
finite fields, Sém. Bourbaki 430, 1973; Okounkov, Brunn–Minkowski inequality for multiplicities,
1996.
-/

/-!
## Forms of bounded defect: flags times the volume of a cone

The lower Iwahori subgroup is `parahoric W Fin.val`.
-/

section FlagsAndVolume

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.Matrix.Module _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Fintype _root_.Finsupp _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Set _root_.Set _root_.Filter

namespace New

variable {N k : ℕ}
  {W K : Type} [NeZero N] [CommRing W] [IsLocalRing W] [Field K]

/-- The defect of a vector `β` indexed by `(b, s) ∈ Fin k × ZMod N`, at the letter `i` along the
root `(b, b')`, is the linear form with coefficients `T.defectWeight i b b'`, namely
`β v + ∑ s, ± P ^ ((s - i) mod N) * (β (b', s) - β (b, s)) / (q - 1)`, with the sign `+` at even
`s`, and `v = (b', i)` for even `i`, `v = (b, i)` for odd `i`. The set `T.defectCone a h` consists
of the real vectors `β` whose defect, at every letter, is at most `h` along the simple root
`(a, a + 1)` and at most `0` along the other simple roots `(b, b + 1)`. For `h = 0` these are
Pieri's inequalities, see `New.FrobeniusCycle.permStep_mem_defectCone_iff`. The condition `β ≥ 0` is
not part of this set; it comes with the slab. -/
def FrobeniusCycle.defectCone (T : FrobeniusCycle N W K) (a : Fin k) (h : ℝ) :
    Set (Fin k × ZMod N → ℝ) :=
  {β : Fin k × ZMod N → ℝ |
    ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' → T.defectWeight i b b' ⬝ᵥ β ≤
      (if b = a then h else 0)}

/-- The vectors `β ≥ 0` with degree `∑ b, β (b, s)` in `[D s - 1, D s]` for each letter `s`, and
with defect at every letter at most `h` along `(a, a + 1)` and at most `0` along the other simple
roots `(b, b + 1)`, form a convex set. -/
lemma FrobeniusCycle.convex_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K) (a : Fin k)
    (h : ℝ) (D : ZMod N → ℝ) :
    Convex ℝ (T.defectCone a h ∩ degreeSlab k D) := by
  rintro x ⟨hx_cone, hx_nonneg, hx_deg⟩ y ⟨hy_cone, hy_nonneg, hy_deg⟩ s t hs ht hst
  refine ⟨fun i b b' hb ↦ ?_, add_nonneg (smul_nonneg hs hx_nonneg) (smul_nonneg ht hy_nonneg),
    fun j ↦ ?_⟩
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
    exact convex_Iic (if b = a then h else 0) (hx_cone i b b' hb) (hy_cone i b b' hb) hs ht hst
  · simpa [univ.mul_sum, sum_add_distrib] using
      convex_Icc (D j - 1) (D j) (hx_deg j) (hy_deg j) hs ht hst

omit [NeZero N] in
/-- In characteristic `T.p`, the values of the embedding `T.embedding s` of each letter `s` are
fixed by raising to the power `q ^ j`, with `q = T.q = P ^ N`. -/
lemma FrobeniusCycle.embedding_pow_q_pow (T : FrobeniusCycle N W K) [CharP K T.p]
    (s : ZMod N) (y : W) (j : ℕ) :
    T.embedding s y ^ T.q ^ j = T.embedding s y := by
  have h_dvd := T.frobenius_pow_congr (N * j) s y
  rw [show s + (N * j : ℕ) = s by simp [ZMod.natCast_self], CharP.cast_eq_zero K T.p,
    zero_dvd_iff, sub_eq_zero] at h_dvd
  rw [q, ← pow_mul, ← h_dvd]

/-- In characteristic `T.p`, the linear substitution `T.polyAction g` by which a matrix `g` acts on
polynomials over `K` commutes with the substitution `x ↦ x ^ m` of the variables, for every power
`m` of `q = T.q`. -/
lemma FrobeniusCycle.polyAction_commute_expand (T : FrobeniusCycle N W K) [CharP K T.p]
    {m j : ℕ} (hm : m = T.q ^ j) (g : GL (Fin k) W) :
    Commute (T.polyAction g) (expand m) := by
  -- Raising to the power `m` is additive and fixes the entries of the twisted matrices.
  have : Fact (Nat.Prime T.p) := Fact.mk T.prime
  have h_pow : m = T.p ^ (T.frobExp * (N * j)) := by simp [hm, pow_mul]
  have h_fixed (s : ZMod N) (y : W) : T.embedding s y ^ m = T.embedding s y := by
    rw [hm, T.embedding_pow_q_pow]
  subst h_pow
  refine algHom_ext fun y ↦ ?_
  simp [polyAction_X, sum_pow_char_pow, mul_pow, ← C_pow, letterMatrix, h_fixed]

/-- Let `T` be a Frobenius cycle from the local ring `W` to the field `K`: ring maps `ι s : W → K`,
one for each letter `s ∈ ℤ/N`, with `ι (s + 1) ≡ ι s ^ P` modulo the prime `T.p`. A matrix
`g ∈ GL_k(W)` acts on polynomials in the variables `x (b, s)`, `b < k`, by the linear substitution
`T.polyAction g`, given in the letter `s` by `ι s g` for even `s` and by `ι s` of the inverse
transpose of `g` for odd `s`. This action keeps the degree in each letter: if `x ^ ε` occurs in the
translate by `g` of the monomial `x ^ γ`, then `ε` and `γ` have the same degree in the letter
`s`. -/
lemma FrobeniusCycle.sum_eq_of_coeff_polyAction_monomial (T : FrobeniusCycle N W K)
    {g : GL (Fin k) W} {γ ε : Fin k × ZMod N →₀ ℕ}
    (hε : (T.polyAction g (monomial γ 1)).coeff ε ≠ 0) (s : ZMod N) :
    ∑ b : Fin k, ε (b, s) = ∑ b : Fin k, γ (b, s) := by
  -- The translate is a product of powers of linear forms, each in the variables of one letter,
  -- so it is homogeneous for the weight `c` that counts the degree in the letter `s`.
  let c (x : Fin k × ZMod N) : ℕ := if x.2 = s then 1 else 0
  have h_linear (x : Fin k × ZMod N) : IsWeightedHomogeneous c (T.polyAction g (X x)) (c x) := by
    rw [polyAction_X]
    exact .sum _ _ _ fun b _ ↦ (isWeightedHomogeneous_X K c (b, x.2)).C_mul _
  have h_homogeneous : IsWeightedHomogeneous c (T.polyAction g (monomial γ 1))
      (∑ x : Fin k × ZMod N, γ x • c x) := by
    simpa [monomial_eq, Finsupp.prod_pow] using
      IsWeightedHomogeneous.prod univ _ _ fun x _ ↦ (h_linear x).pow (γ x)
  simpa [c, weight_eq_sum, sum_prod_type] using h_homogeneous hε

/-! ### Powers -/

/-- An exponent in the class `u` modulo `m` whose degree in each letter `s` lies in
`[m k, m k + m]`: the number `m (k - ⌊(∑ b, u (b, s)) / m⌋)` is added to the entry of `u` at the
index `(a, s)`. -/
noncomputable def residueExponent (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) :
    Fin k × ZMod N →₀ ℕ :=
  equivFunOnFinite.symm fun x : Fin k × ZMod N ↦
    u x + m * if x.1 = a then k - (∑ b : Fin k, (u (b, x.2)).val) / m else 0

/-- The exponent `New.residueExponent a u` lies in the class `u` modulo `m`. -/
lemma residueExponent_mod (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) (x : Fin k × ZMod N) :
    residueExponent a u x % m = u x := by
  rw [residueExponent, equivFunOnFinite_symm_apply_apply, Nat.add_mul_mod_self_left,
    mod_eq_of_lt (u x).is_lt]

/-- The exponent `residueExponent a u` has the entries `u (b, s) < m`, with `m (k - ⌊d / m⌋)` added
where `b = a`, for `d = ∑ b, u (b, s)`. Its degree in each letter `s` lies in `[m k, m k + m]`. -/
lemma sum_residueExponent_mem_Icc (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) (s : ZMod N) :
    ∑ b : Fin k, residueExponent a u (b, s) ∈ Set.Icc (m * k) (m * k + m) := by
  set d : ℕ := ∑ b : Fin k, (u (b, s)).val with hd
  have h_sum : ∑ b : Fin k, residueExponent a u (b, s) = d + m * (k - d / m) := by
    simp [residueExponent, sum_add_distrib, hd]
  have h_le : d ≤ m * k :=
    calc d ≤ ∑ _b : Fin k, m := sum_le_sum fun b _ ↦ (u (b, s)).is_lt.le
      _ = m * k := by simp [mul_comm]
  have h_split : m * (k - d / m) + m * (d / m) = m * k := by
    rw [← mul_add, Nat.sub_add_cancel (Nat.div_le_of_le_mul h_le)]
  have h_div : m * (d / m) + d % m = d := Nat.div_add_mod d m
  have h_mod : d % m < m := Nat.mod_lt d (u (a, s)).pos
  rw [h_sum, Set.mem_Icc]
  omega

/-- Packing of a family `F` of forms of degree `n` in each letter, one for each class `u` of
exponents modulo `m`, into the polynomial `∑ u, F u (x ^ m) * x ^ γ u`, with
`γ u = New.residueExponent a u`. -/
noncomputable def powerPacking (a : Fin k) (n m : ℕ) :
    ((Fin k × ZMod N → Fin m) → Exponents N k n → K) →ₗ[K] MvPolynomial (Fin k × ZMod N) K :=
  ∑ u : Fin k × ZMod N → Fin m, .mulRight K (monomial (residueExponent a u) 1) ∘ₗ
    (expand m).toLinearMap ∘ₗ polyOfCoeffs ∘ₗ .proj u

/-- Substituting `x ^ m` for the variables `x` in the form with coefficients `G` multiplies its
exponents by `m`. -/
lemma expand_polyOfCoeffs {n : ℕ} (m : ℕ) (G : Exponents N k n → K) :
    expand m (polyOfCoeffs G) = ∑ δ : Exponents N k n, monomial (m • exponentOf δ) (G δ) := by
  simp [polyOfCoeffs, expand_monomial]

lemma powerPacking_apply {n m : ℕ} {a : Fin k}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} :
    powerPacking a n m F = ∑ u : Fin k × ZMod N → Fin m,
      expand m (polyOfCoeffs (F u)) * monomial (residueExponent a u) 1 := by
  simp [powerPacking]

/-- Let `T` be a Frobenius cycle from the local ring `W` to the field `K` of characteristic `T.p`:
ring maps `ι s : W → K`, one for each letter `s ∈ ℤ/N`, with `ι (s + 1) ≡ ι s ^ P` modulo the prime
`T.p`. Here `P = T.P` is a power of `T.p`, the residue field of `W` has `q = T.q = P ^ N` elements,
and the letters are alternately even and odd (`T.isEven`). A matrix `g ∈ GL_k(W)` acts on
polynomials in the variables `x (b, s)`, `b < k`, by the linear substitution `T.polyAction g`, given
in the letter `s` by `ι s g` for even `s` and by `ι s` of the inverse transpose of `g` for odd `s`.
Let `m` be a power of `q`. The forms `F u`, of degree `n` in each letter, are packed into
`powerPacking a n m F = ∑ u, F u (x ^ m) * x ^ γ u`, where `γ u = residueExponent a u` is the vector
`u` of residues modulo `m` with `m (k - ⌊(∑ b, u (b, s)) / m⌋)` added at each index `(a, s)`.
Translating by `g` replaces each monomial `x ^ γ u` by its translate and each `F u` by its
translate, which has the coefficients `T.letterRep n g *ᵥ F u`; here `T.letterRep n g` is the matrix
of the action on such forms. -/
lemma FrobeniusCycle.polyAction_powerPacking (T : FrobeniusCycle N W K) {n m j : ℕ} {a : Fin k}
    {g : GL (Fin k) W} {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} [CharP K T.p]
    (hm : m = T.q ^ j) :
    T.polyAction g (powerPacking a n m F) =
      ∑ u : Fin k × ZMod N → Fin m, ∑ δ : Exponents N k n,
        monomial (m • exponentOf δ) ((T.letterRep n g *ᵥ F u) δ) *
          T.polyAction g (monomial (residueExponent a u) 1) := by
  have h_comm (f : MvPolynomial (Fin k × ZMod N) K) :
      T.polyAction g (expand m f) = expand m (T.polyAction g f) :=
    AlgHom.congr_fun (T.polyAction_commute_expand hm g).eq f
  simp only [powerPacking_apply, map_sum, map_mul, h_comm, polyAction_polyOfCoeffs,
    expand_polyOfCoeffs (m := m) (G := T.letterRep n g *ᵥ _), Finset.sum_mul]

/-- Let `T` be a Frobenius cycle over a field `K` of characteristic `T.p`, and let `m` be a power of
the number `T.q` of elements of the residue field of `W`. The forms `F u`, of degree `n` in each
letter, are packed into `powerPacking a n m F = ∑ u, F u (x ^ m) * x ^ γ u`, where the exponent
`γ u` is the class `u` modulo `m` with multiples of `m` added at the index `a`. Each exponent `α` of
the translate of this polynomial by `g ∈ GL_k(W)` is `m δ + ε`, where `δ` is an exponent of the
translate `T.letterRep n g *ᵥ F u` of some `F u` and `ε` has degree in `[m k, m k + m]` in each
letter. -/
lemma FrobeniusCycle.exists_eq_add_of_coeff_polyAction_powerPacking (T : FrobeniusCycle N W K)
    {n m j : ℕ} {a : Fin k} {g : GL (Fin k) W} {α : Fin k × ZMod N →₀ ℕ}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} [CharP K T.p] (hm : m = T.q ^ j)
    (hα : (T.polyAction g (powerPacking a n m F)).coeff α ≠ 0) :
    ∃ (u : Fin k × ZMod N → Fin m) (δ : Exponents N k n) (ε : Fin k × ZMod N →₀ ℕ),
      α = m • exponentOf δ + ε ∧
      (T.letterRep n g *ᵥ F u) δ ≠ 0 ∧
      ∀ s : ZMod N, ∑ b : Fin k, ε (b, s) ∈ Set.Icc (m * k) (m * k + m) := by
  classical
  obtain ⟨u, δ, hδ⟩ : ∃ (u : Fin k × ZMod N → Fin m) (δ : Exponents N k n),
      (monomial (m • exponentOf δ) ((T.letterRep n g *ᵥ F u) δ) *
        T.polyAction g (monomial (residueExponent a u) 1)).coeff α ≠ 0 := by
    by_contra! h_zero
    simp [T.polyAction_powerPacking hm, coeff_sum, h_zero] at hα
  obtain ⟨ε, rfl⟩ : ∃ ε, α = m • exponentOf δ + ε := le_iff_exists_add.1 <| by
    by_contra h_not_le
    simp [coeff_monomial_mul', h_not_le] at hδ
  rw [coeff_monomial_mul] at hδ
  refine ⟨u, δ, ε, rfl, left_ne_zero_of_mul hδ, fun s ↦ ?_⟩
  rw [T.sum_eq_of_coeff_polyAction_monomial (right_ne_zero_of_mul hδ) s]
  exact sum_residueExponent_mem_Icc a u s

/-- Let `T` be a Frobenius cycle over a field `K` of characteristic `T.p`, and let `m` be a power of
the number `T.q` of elements of the residue field of `W`. The forms `F u`, of degree `n` in each
letter, are packed into `powerPacking a n m F = ∑ u, F u (x ^ m) * x ^ γ u`, where the exponent
`γ u` is the class `u` modulo `m` with multiples of `m` added at the index `a`. Each exponent `α` of
the translate of this polynomial by `g ∈ GL_k(W)` has degree in `[m (n + k), m (n + k + 1)]` in each
letter `s`. -/
lemma FrobeniusCycle.sum_mem_Icc_of_coeff_polyAction_powerPacking (T : FrobeniusCycle N W K)
    {n m j : ℕ} {a : Fin k} {g : GL (Fin k) W} {α : Fin k × ZMod N →₀ ℕ}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} [CharP K T.p] (hm : m = T.q ^ j)
    (hα : (T.polyAction g (powerPacking a n m F)).coeff α ≠ 0) (s : ZMod N) :
    ∑ b : Fin k, α (b, s) ∈ Set.Icc (m * (n + k)) (m * (n + k + 1)) := by
  obtain ⟨u, δ, ε, rfl, -, hε⟩ := T.exists_eq_add_of_coeff_polyAction_powerPacking hm hα
  have h_deg : ∑ b : Fin k, exponentOf δ (b, s) = n := by
    simpa [exponentOf, degree_eq_sum] using (δ s).degree_eq
  have h_sum : ∑ b : Fin k, (m • exponentOf δ + ε) (b, s) = m * n + ∑ b : Fin k, ε (b, s) := by
    simp [sum_add_distrib, ← h_deg, Finset.mul_sum]
  have h_range := Set.mem_Icc.1 (hε s)
  rw [h_sum, Set.mem_Icc]
  constructor <;> linarith

/-- Let `m` be a power of `q`, let `L = levi W (twoBlock k a')` be the group of block diagonal
matrices with blocks `a'` and `k - a'`, and let `g ∈ L`. Let the `F u` lie in
`T.defectConditions n a a' ⊥ h`, the space of forms of degree `n` in each letter whose translates by
`L` have coefficient in the ideal `⊥`, that is `0`, at every exponent of defect above `h` along
`(a, a')` at some letter. Then each exponent `α` of the translate by `g` of the packed polynomial
`∑ u, F u (x ^ m) * x ^ residueExponent a u` has defect at most `m (h + 2 (k + 1))` along `(a, a')`,
at every letter `i`. -/
lemma FrobeniusCycle.weight_defectWeight_le_of_coeff_polyAction_powerPacking
    (T : FrobeniusCycle N W K) {n m j : ℕ} {a a' : Fin k} {h : ℝ} {g : GL (Fin k) W}
    {α : Fin k × ZMod N →₀ ℕ} {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} [CharP K T.p]
    (hm : m = T.q ^ j) (hF : ∀ u : Fin k × ZMod N → Fin m, F u ∈ T.defectConditions n a a' ⊥ h)
    (hg : g ∈ levi W (twoBlock k a')) (hα : (T.polyAction g (powerPacking a n m F)).coeff α ≠ 0)
    (i : ZMod N) :
    weight (T.defectWeight i a a') α ≤ m * (h + 2 * (k + 1)) := by
  obtain ⟨u, δ, ε, rfl, hδ, hε⟩ := T.exists_eq_add_of_coeff_polyAction_powerPacking hm hα
  have hδ_le : weight (T.defectWeight i a a') (exponentOf δ) ≤ h :=
    not_lt.1 fun h_lt ↦ hδ (hF u g hg δ ⟨i, h_lt⟩)
  have hε_le : |weight (T.defectWeight i a a') ε| ≤ 2 * (m * k + m) :=
    T.abs_weight_defectWeight_le fun s ↦ mod_cast (hε s).2
  rw [map_add, map_nsmul, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hδ_le (cast_nonneg m), le_of_abs_le hε_le]

/-! ### Least height -/

/-- Let the height of a variable be its row index at even letters and minus its row index at odd
letters. In characteristic `T.p`, a matrix `g` that is lower triangular modulo the maximal ideal
sends the variable `u` to a multiple of itself, by a diagonal entry of `T.letterMatrix u.2 g`, plus
a linear combination of variables of height at least `height u + 1`. The latter is stated as
membership in the Gauss filtration for the heights and the powers of the square root
`T.sqrtPrime = 0` of `T.p`. -/
lemma FrobeniusCycle.polyAction_X_sub_mem_gaussFiltration (T : FrobeniusCycle N W K) [CharP K T.p]
    {g : GL (Fin k) W} (hg : g ∈ parahoric W Fin.val) {height : Fin k × ZMod N → ℝ}
    (h_height : ∀ y : Fin k × ZMod N, height y = if T.isEven y.2 then (y.1 : ℝ) else -y.1)
    (u : Fin k × ZMod N) :
    T.polyAction g (X u) - C (T.letterMatrix u.2 g u.1 u.1) * X u ∈
      gaussFiltration (adicFiltration T.sqrtPrime) height (height u + 1) := by
  rw [polyAction_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ u.1), add_sub_cancel_left]
  simp_rw [C_mul_X_eq_monomial]
  refine sum_mem fun c hc ↦ monomial_mem_gaussFiltration (mem_adicFiltration_of_nonpos ?_)
  intro (h_ne : T.letterMatrix u.2 g c u.1 ≠ 0)
  -- An entry on the wrong side of the diagonal is divisible by `p = 0`.
  have h_not_dvd : ¬(T.p : K) ∣ T.letterMatrix u.2 g c u.1 := by
    simpa [CharP.cast_eq_zero K T.p] using h_ne
  have hc_ne : c.val ≠ u.1.val := Fin.val_ne_of_ne (ne_of_mem_erase hc)
  have h_greater : height u + 1 ≤ height (c, u.2) := by
    cases h_even : T.isEven u.2 with
    | true =>
      have h_side : u.1.val + 1 ≤ c.val := hc_ne.symm.lt_of_le <| not_lt.1 fun h_lt ↦
        h_not_dvd (T.p_dvd_letterMatrix_of_mem_parahoric_of_isEven u.2 hg h_even h_lt)
      simpa [h_height, h_even] using (mod_cast h_side : (u.1.val + 1 : ℝ) ≤ c.val)
    | false =>
      have h_side : c.val + 1 ≤ u.1.val := hc_ne.lt_of_le <| not_lt.1 fun h_lt ↦
        h_not_dvd (T.p_dvd_letterMatrix_of_mem_parahoric_of_not_isEven u.2 hg h_even h_lt)
      simp only [h_height, h_even, Bool.false_eq_true, ite_false]
      linarith [(mod_cast h_side : (c.val + 1 : ℝ) ≤ u.1.val)]
  simpa [weight_single] using h_greater

/-! ### The shift -/

/-- The defect of a vector `β` indexed by `(b, s) ∈ Fin k × ZMod N`, at the letter `i` along the
root `(a, a')`, is the linear form with coefficients `T.defectWeight i a a'`, namely `β v + ∑ s, ± P
^ ((s - i) mod N) * (β (a', s) - β (a, s)) / (q - 1)`, with the sign `+` at even `s`, where
`v = T.rootVar a a' i` is `(a', i)` for even `i` and `(a, i)` for odd `i`. Let
`β = permStep T.isEven T.P 1 ν`, that is, `β (b, s) = ± (P * ν (b, s + 1) - ν (b, s))` with the same
signs. Then the defect of `β` is `β v - (ν (a, i) - ν (a', i))`. -/
lemma FrobeniusCycle.defectWeight_dotProduct_permStep (T : FrobeniusCycle N W K) {a a' : Fin k}
    (i : ZMod N) (ν : Fin k × ZMod N → ℝ) :
    T.defectWeight i a a' ⬝ᵥ permStep T.isEven T.P 1 ν =
      permStep T.isEven T.P 1 ν (T.rootVar a a' i) - (ν (a, i) - ν (a', i)) := by
  -- Each letter `s` contributes `telescope (s - 1) - telescope s`, and these terms cancel in the
  -- sum over all letters. The letter `i` contributes the right side in addition.
  have hq : ((T.p : ℝ) ^ T.frobExp) ^ N - 1 ≠ 0 := mod_cast (sub_pos.2 T.one_lt_q).ne'
  let telescope (s : ZMod N) : ℝ :=
    T.P ^ (1 + (s - i).val) * (ν (a, s + 1) - ν (a', s + 1)) / (T.q - 1)
  have h_prev (s : ZMod N) : telescope (s - 1) =
      T.P ^ (if s = i then N else (s - i).val) * (ν (a, s) - ν (a', s)) / (T.q - 1) := by
    simp [telescope, one_add_val_sub_one_sub]
  have h_letter (s : ZMod N) :
      ∑ b : Fin k, T.defectWeight i a a' (b, s) * permStep T.isEven T.P 1 ν (b, s) =
        telescope (s - 1) - telescope s +
        if s = i then permStep T.isEven T.P 1 ν (T.rootVar a a' i) - (ν (a, i) - ν (a', i))
        else 0 := by
    rw [h_prev]
    simp only [telescope, defectWeight, rootVar, one_add_val_sub_one_sub]
    -- Only the rows a and a' contribute; the cases are s = i or not, and the parity of s.
    rcases eq_or_ne s i with rfl | hs <;> by_cases h_even : T.isEven s <;>
      simp [div_eq_mul_inv, sub_mul, *] <;> field
  have h_circle : ∑ s : ZMod N, telescope (s - 1) = ∑ s : ZMod N, telescope s :=
    (Equiv.subRight 1).sum_comp telescope
  rw [dotProduct, Fintype.sum_prod_type_right, sum_congr rfl fun s _ ↦ h_letter s]
  simp [sum_add_distrib, h_circle, -permStep_apply]

/-- There is an integral vector `σ ≥ 0` of degree `∑ b, σ (b, s)` at most `P ^ (2 (a + 1)) - 1` in
each letter `s` that lies in `T.defectCone a (-1)`: its defect, at every letter, is at most `-1`
along `(a, a + 1)` and at most `0` along the other simple roots `(b, b + 1)`. -/
lemma FrobeniusCycle.exists_mem_defectCone_sum_le (T : FrobeniusCycle N W K) (a : Fin k) :
    ∃ σ ∈ T.defectCone a (-1),
      0 ≤ σ ∧
      (∀ x : Fin k × ZMod N, ∃ z : ℤ, σ x = z) ∧
      ∀ s : ZMod N, ∑ b : Fin k, σ (b, s) ≤ (T.P ^ (2 * (a.val + 1)) - 1 : ℝ) := by
  -- Let `μ = (P ^ (2 a), …, P ^ 2, 1, 0, …, 0)`, and let `ν` be `μ` at even and `P μ` at odd
  -- letters. Then `σ = permStep ν` is `(P ^ 2 - 1) μ` at even and `0` at odd letters.
  have hP_sq : (0 : ℝ) ≤ T.P ^ 2 - 1 := sub_nonneg.2 (one_le_pow₀ T.one_lt_P.le)
  let μ (b : Fin k) : ℝ := if b ≤ a then (T.P ^ 2) ^ (a.val - b) else 0
  let ν (x : Fin k × ZMod N) : ℝ := (if T.isEven x.2 then 1 else T.P : ℝ) * μ x.1
  have hμ_nonneg (b : Fin k) : 0 ≤ μ b := ite_nonneg (by positivity) le_rfl
  have hμ_sum : ∑ b : Fin k, μ b = ∑ j ∈ range (a.val + 1), (T.P ^ 2 : ℝ) ^ j := by
    simp only [μ, Fin.le_def]
    rw [Fin.sum_univ_eq_sum_range fun j : ℕ ↦ if j ≤ a.val then _ ^ (a.val - j) else (0 : ℝ),
      ← sum_filter, show (range k).filter (· ≤ a.val) = range (a.val + 1) by grind]
    exact sum_range_reflect (fun j : ℕ ↦ (T.P ^ 2 : ℝ) ^ j) (a.val + 1)
  have hμ_succ (b b' : Fin k) (hb : b.val + 1 = b') :
      μ b = T.P ^ 2 * μ b' + if b = a then 1 else 0 := by
    rcases lt_trichotomy b a with h_lt | rfl | h_gt
    · simp only [μ, ite_eq_left h_lt.le, ite_eq_left (show b' ≤ a by omega), ite_eq_right h_lt.ne,
        show a.val - b = (a.val - b') + 1 by omega]
      ring
    · simp [μ, show ¬b' ≤ b by omega]
    · simp [μ, h_gt.ne', show ¬b' ≤ a by omega, h_gt.not_ge]
  have hσ (b : Fin k) (i : ZMod N) :
      permStep T.isEven T.P 1 ν (b, i) = if T.isEven i then (T.P ^ 2 - 1) * μ b else 0 := by
    by_cases h_even : T.isEven i <;> simp [ν, T.isEven_succ, h_even]; ring
  refine ⟨permStep T.isEven T.P 1 ν, fun i b b' hb ↦ ?_, fun (b, i) ↦ ?_, fun (b, i) ↦ ?_,
    fun s ↦ ?_⟩
  · -- The defects are `P ^ 2 μ b' - μ b` at even and `P (μ b' - μ b)` at odd letters.
    have h_gap : 0 ≤ (T.P ^ 2 - 1) * μ b' := mul_nonneg hP_sq (hμ_nonneg b')
    rw [defectWeight_dotProduct_permStep]
    by_cases h_even : T.isEven i
    · simp only [rootVar, hσ, ν, h_even, ite_true, hμ_succ b b' hb]
      split_ifs <;> linarith
    · simp only [rootVar, hσ, ν, h_even, Bool.false_eq_true, ite_false, hμ_succ b b' hb]
      split_ifs <;> nlinarith
  · rw [hσ]
    exact ite_nonneg (mul_nonneg hP_sq (hμ_nonneg b)) le_rfl
  · refine ⟨if T.isEven i ∧ b ≤ a then (T.P ^ 2 - 1) * (T.P ^ 2) ^ (a.val - b) else 0, ?_⟩
    simp only [hσ, μ]
    by_cases h_even : T.isEven i <;> by_cases hb : b ≤ a <;> simp [h_even, hb]
  · simp only [hσ]
    split_ifs
    · rw [← Finset.mul_sum, hμ_sum, mul_geom_sum, pow_mul]
    · rw [sum_const_zero]
      exact sub_nonneg.2 (one_le_pow₀ T.one_lt_P.le)

/-! ### The count -/

end New

end FlagsAndVolume

/-! ## The volume of a slab and the dimension of the forms of bounded defect -/
end GRHReadable
end


