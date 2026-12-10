-- Prove2me | Definitions.hex_f3.hex_db.Def_GRHReadableT044
-- name    : GRHReadableT044
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:17:43.570975+00:00
-- url     : https://prove2.me/theorems/f3dbeb4f-32e9-5bfa-b282-f47efaeba742
-- title:
--   Definitions bundle GRHReadableT044 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 113 declarations of that development: 20 definitions, 1 inductive type or structure, 4 instances and 88 theorems. The definitions and types are `GRHReadable.New.CoordChange`, `GRHReadable.New.CoordChange.map`, `GRHReadable.New.Exchange.IsOrthoIntegral`, `GRHReadable.New.Fock.detTwist`, `GRHReadable.New.G.blockEmb`, `GRHReadable.New.NegIndex`, `GRHReadable.New.PosIndex`, `GRHReadable.New.Space.boxProd`, `GRHReadable.New.Space.finitePart`, `GRHReadable.New.Space.heisenbergCombination`, `GRHReadable.New.Space.rawTheta`, `GRHReadable.New.Space.schrodingerOp`, `GRHReadable.New.Space.θ`, `GRHReadable.New.finCoord`, `GRHReadable.New.hyperbolicSigns`, `GRHReadable.New.hyperbolicSpace`, `GRHReadable.New.localInner`, `GRHReadable.New.lowerMask`, `GRHReadable.New.schrodingerAct`, `GRHReadable.New.schrodingerCombination`, `GRHReadable.New.signBlocks`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.CM.Integrality.TorsionValues`, `Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction`, `Lib.DiscreteSeries.FlenstedJensen.FlagDensities`, `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`, `Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`, `Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs`, `Lib.General.LinearAlgebra.MinorProducts`, `Lib.Weil.Construction.AdelicRepresentation`, `Lib.Weil.Construction.ProductsAndTransport`, `Lib.Weil.Construction.VacuumProjections`, `Lib.Weil.Fock.OscillatorPair`, `Lib.Weil.Fock.PolynomialVectors`, `Lib.Weil.MixedModel.IsotropicSplitting`, `Lib.Weil.MixedModel.NamedData`, `Lib.Weil.MixedModel.SchwartzBruhat`.
--
--   **Imports.** It imports the bundles `GRHReadableT032` and `GRHReadableT035` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT060`, `GRHReadableT061`, `GRHReadableT062`, `GRHReadableT063`, `GRHReadableT064`, `GRHReadableT065`, `GRHReadableT066` and `GRHReadableT067`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_75.hex_d6.Def_GRHReadableT035

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.TorsionValues
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

lemma mem_valRingCp_iff_norm_le_one {x : ℂ_[p]} : x ∈ valRingCp p ↔ ‖x‖ ≤ 1 := Iff.rfl

end New.CMLattice

/-!
## Torsion values and their norms

The proof of `max_norm_torsionValue` rests on three facts: doubling raises the norm of the nonzero
pair `(θ[u]², σ[u]²)` to the fourth power, this norm depends only on `u` modulo `Λ`, and modulo
`Λ` the orbit of a torsion point under doubling is finite.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-!
## Invariant inner products, twists and the filtration M_s

* `New.HCParam.casimirKValue`: the number |ν + ρ_c|² − |ρ_c|², with 2ρ_c given by `New.twoRho`.
-/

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

theorem filtration_mono : Monotone (ρ.filtration ε x) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

theorem self_mem_filtration : x ∈ ρ.filtration ε x s :=
  filtration_mono s.zero_le (mem_sInf.2 fun _W hW ↦ hW.1)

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
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MinorProducts
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.Matrix.IsAccretive.weightMinors_ne_zero _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

lemma conj_weightMinors : conj (weightMinors w x) = weightMinors w xᴴ := by
  have h_map (F : ℤ → ℂ) : conj (∏ᶠ t, F t) = ∏ᶠ t, conj (F t) := conjAe.toMulEquiv.map_finprod F
  simp [weightMinors, h_map, apply_ite conj]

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
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

attribute [local simp] _root_.GRHReadable.New.mem_blockDiagAlg
theorem blockDiagPart_mem (x : Matrix n n ℂ) : blockDiagPart ε x ∈ blockDiagAlg ε :=
  mem_blockDiagAlg.mpr fun i j h_sign ↦ by simp [blockDiagPart, h_sign]

/-- The matrix inverse of an element `k` of `New.maxCompactU ε`, the group of unitary matrices in
`U(diag ε)`, is its conjugate transpose. -/
theorem maxCompactU.coe_inv (k : maxCompactU ε) :
    (k : Matrix n n ℂ)⁻¹ = (k : Matrix n n ℂ)ᴴ := by
  let k' : U (1 : Matrix n n ℂ) := ⟨k, Subgroup.mem_subgroupOf.mp k.prop⟩
  exact inv_eq_left_inv (mem_unitaryGroup_iff'.mp (U_one_mem_unitaryGroup k'))


/-! ### Products with a block diagonal matrix -/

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
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponentials in U(diag ε) and holomorphic extension of coefficients of highest vectors

The group is `New.USign ε = U(diag ε)` with compact subgroup `New.maxCompactU ε = U(diag ε) ∩ U(n)`.
Every element of the compact subgroup is an exponential, and every element of the group is a product
of two exponentials, so each element is joined to `1` by an analytic path in the group. A function
`F` on a product of copies of this group is holomorphic of weight `u` for the order `o`
(`New.IsHolOfWeight ε o u F ε'`) if it extends analytically to products `h * b` of tuples by
`F' (h * b) = (∏ τ, diagChar (u τ) (b τ)) * F h`. Here each `b τ` is triangular for `o`, and `h τ`,
`b τ` are block diagonal for `ε'` (no condition for `ε' = 1`). For injective `o`, products of
principal minors `New.weightMinors` of dominant weights (`weightMinors l g` is the product over
integers `t` of the principal minor of `g` on `{i | t ≤ l i}`, divided by `det g` when `t ≤ 0`) and
coefficients of highest vectors are such functions. For dominant weights the file computes their
weighted means over circles and, for a single copy of the group, their integrals against
`conj (weightMinors w)` over `New.maxCompactU ε`.

## Main definitions and results

* `New.exists_expU_eq_maxCompactU`: an element of the compact subgroup
  `New.maxCompactU ε = U(diag ε) ∩ U(n)` is the exponential of a block diagonal element of the Lie
  algebra (take the logarithm by the functional calculus).
* `New.exists_eq_expU_mul_expU`: every element of the group is a product of two exponentials, by the
  polar decomposition `New.exists_polar`.
* `New.isHolOfWeight_weightMinors`, `New.HCParam.IsKHighest.isHolOfWeight_coeffMap`: products of
  principal minors `New.weightMinors` and coefficients of highest vectors are holomorphic of a
  weight (`New.IsHolOfWeight`).
* `New.IsHolOfWeight.integral_mul_conj_weightMinors`: the integral of `F` against
  `conj (weightMinors w)` over the compact group `New.maxCompactU ε`.

Notions from other files:
* `New.unitaryLie J`, `New.expU`: the Lie algebra of U(J), made of the matrices `X` with
  `Xᴴ J + J X = 0`, and its exponential map to U(J).
* `New.blockDiagAlg ε`: the matrices that commute with `diag ε` (`New.signMatrix ε`), that is the
  block diagonal matrices for the signs `ε`.
* `New.IsBorelMatrix o b`: `b` is invertible and `b i j = 0` whenever `o j < o i`.
* `New.diagChar w b`: the product `∏ i, b i i ^ w i` of powers of the diagonal entries.
* `New.IsKDominant ε o w`: `w j ≤ w i` whenever `ε i = ε j` and `o i < o j`.

## Relation to the literature

Known result: the coefficient of the highest vector of a holomorphic discrete series representation
and its reproducing property. Here the setting is powers of U(p,q), using functions on the group
that extend holomorphically to the group times a Borel subgroup instead of the bounded domain.
Source: Harish-Chandra, Representations of semisimple Lie groups IV-VI, Amer. J. Math. 77 (1955), 78
(1956); A. Knapp (1986); A. Koranyi, A simplified approach to the holomorphic discrete series, arXiv
2312.16350.
-/

/-! ## Exponentials in U(diag ε) and its maximal compact subgroup -/

/-!
## Holomorphic functions of weight u: coefficients of highest vectors and circle means

The extension of coefficients and the circle mean both use a local factorisation `y = a * b` near
`1` with `b` triangular, which the inverse function theorem gives (`New.exists_borel_chart`).
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.Topology _root_.GRHReadable.Circle _root_.Circle _root_.Filter _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Metric _root_.ComplexConjugate _root_.Matrix.Norms.L2Operator _root_.ContinuousLinearMap _root_.GRHReadable.New.U

variable {n Φ : Type} [Fintype n] [DecidableEq n] [Fintype Φ] (ε ε' : n → ℤˣ) (o : n → ℤ)

/-- The part of a matrix strictly below the diagonal for the order `o`, inside the blocks of `ε`. -/
@[simp]
noncomputable abbrev lowerMask : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  entryMask fun i j ↦ o j < o i ∧ ε i = ε j

variable {ε ε' : n → ℤˣ} {o : n → ℤ} {M X : Type*} [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The product of principal minors `weightMinors w` is continuous along a continuous family of
invertible matrices. -/
@[fun_prop]
theorem DiscreteSeries.continuous_weightMinors {X : Type*} {w : n → ℤ} [TopologicalSpace X]
    {f : X → Matrix n n ℂ} (hf : Continuous f) (h_det : ∀ a : X, (f a).det ≠ 0) :
    Continuous fun a : X ↦ weightMinors w (f a) :=
  continuous_iff_continuousAt.2 fun a ↦
    (analyticAt_weightMinors (h_det a)).continuousAt.comp hf.continuousAt

/-- For an integer vector `w`, let `w.kTypeNormSq` be the integral of the squared norm of
`weightMinors w k` (a product of principal minors of `k`) for the Haar measure of
`K = U(diag ε) ∩ U(n)`. It is positive. -/
@[simp]
theorem kTypeNormSq_pos (w : HCParam ε) : 0 < w.kTypeNormSq := by
  -- The integrand is continuous, nonnegative and nonzero at `k = 1`.
  have h_cont : Continuous fun k : maxCompactU ε ↦ ‖weightMinors w (k : USign ε)‖ ^ 2 := by
    fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])
  unfold HCParam.kTypeNormSq
  exact integral_pos_of_integrable_nonneg_nonzero (x := 1) h_cont
    (h_cont.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun k ↦ sq_nonneg _) (by simp)

/-- For `|s| = 1` the matrix `diag (s ^ o)` is invertible and triangular for the order `o`. -/
@[simp]
theorem isBorelMatrix_diagonal (s : Circle) :
    IsBorelMatrix o (diagonal fun i : n ↦ (s : ℂ) ^ o i) := by
  simp [IsBorelMatrix, blockTriangular_diagonal, prod_eq_zero_iff, zpow_ne_zero]

/-- A function on a product of copies of `U(diag ε)` that is holomorphic of weight `u` (with no
block condition) is continuous. -/
theorem IsHolOfWeight.continuous {u : Φ → n → ℤ} {F : (Φ → USign ε) → ℂ}
    (hF : IsHolOfWeight ε o u F) : Continuous F := by
  -- Taking `b = 1`: `F` agrees with its extension `F'`, which is analytic at every `h`.
  obtain ⟨F', hF'⟩ := hF
  have at_one (h : Φ → USign ε) : AnalyticAt ℂ F' (fun τ ↦ h τ) ∧ F' (fun τ ↦ h τ) = F h := by
    simpa [IsBorelMatrix, blockTriangular_one, diagChar] using hF' h 1
  refine .congr (continuous_iff_continuousAt.2 fun h ↦ ?_) fun h ↦ (at_one h).2
  exact (at_one h).1.continuousAt.comp_of_eq (Continuous.continuousAt (by fun_prop)) rfl

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.FlagDensities
attribute [-instance] _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrals of densities over unitary groups and over the flag variety of `K_ℂ`

We study integrals over unitary groups `G = U(diag ε)` (`New.USign ε`) of functions that are
continuous on invertible matrices and transform under triangular matrices by the modulus character.
Here `New.IsBorelMatrix o b` says that `b` is invertible and upper triangular for the order `o`, `B`
denotes these triangular matrices, `New.diagChar (New.twoRho o _) b = ∏ i, b i i ^ (2ρ) i`, and `o`
is assumed injective. Integrals of such functions over `G` become integrals over an open part of
`U(n)`, and their integral over `U(n)` is invariant under left translation by invertible matrices.
As a consequence, a continuous function on the invertible block diagonal matrices `K_ℂ` that obeys
the same rule block by block has an integral over `K` that is invariant under `K_ℂ`.

## Main definitions and results

* `New.openOrbit`: the set `G B` of products of an element of `G` and a triangular matrix.
* `New.IsFlagDensity`: the transformation rule under triangular matrices.
* `New.integral_mul_left_eq_setIntegral_openOrbit`: the integral over `G` of a translate
  `F (x * g)` equals the integral over the part of `U(n)` in `x G B`.
* `New.integral_unitary_mul_left_of_density`: the integral over `U(n)` of such a function is
  invariant under left translation by an invertible matrix.
* `New.integral_haarK_mul_left_of_density`: the same for densities on `K_ℂ`, integrated over `K`.

Notions from other files:
* `New.USign ε`: the unitary group `U(J)` of the diagonal matrix of signs `J = New.signMatrix ε`.
* `New.twoRho l r`: the sum of the roots selected by `r` that are positive for `l`; its `i`-th entry
  is `#{j | r i j ∧ l j < l i} - #{j | r i j ∧ l i < l j}`.
* `New.lowerLiePart ε 1 o 2⁻¹`: the projection `X ↦ N - J Nᴴ J` to the Lie algebra of `U(J)`, where
  `N` is the part of `X` below the diagonal plus half its diagonal. `New.skewOfReal y` is the
  skew-Hermitian matrix with real coordinates `y`; `New.skewCoords` reads them back (real plus
  imaginary part over `√2` off the diagonal).
* `New.maxCompactU ε`, `New.haarK ε`: the group `K` of the elements of `U(J)` that commute with `J`,
  and its Haar measure of mass one.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Character.FormalDegree` and
`Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` for sources.
-/

namespace New

/-!
## The open orbit of U(p,q) on flags and change of variables

* `New.lintegral_openOrbit_le`: an inequality between integrals over two unitary groups, each
  restricted to a translate of an open orbit.

The inequality holds for any two signatures, so using it both ways gives an equality.
-/

/-!
## Integrals of densities over unitary groups

Both directions of the inequality `New.lintegral_openOrbit_le` give an integral formula for complex
valued densities on the flags of `GL n ℂ`.
-/

/-!
## Densities on the flag variety of `K_ℂ`

The group `K = maxCompactU ε` is a product of two unitary groups, one for each sign, and the
invariance follows from the case of one unitary group by Fubini's theorem.
-/

section Densities

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- The indices `i` of sign `ε i = 1`. -/
abbrev PosIndex (ε : n → ℤˣ) : Type := {i : n // ε i = 1}

/-- The indices `i` of sign `ε i ≠ 1`, that is `ε i = -1`. -/
abbrev NegIndex (ε : n → ℤˣ) : Type := {i : n // ¬ε i = 1}

/-- The block diagonal matrix with the block `a` on the indices of sign `1` and the block `b` on
the others. -/
noncomputable def signBlocks (ε : n → ℤˣ) (a : Matrix (PosIndex ε) (PosIndex ε) ℂ)
    (b : Matrix (NegIndex ε) (NegIndex ε) ℂ) : Matrix n n ℂ :=
  reindex (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1)) (fromBlocks a 0 0 b)

section

variable {a a' : Matrix (PosIndex ε) (PosIndex ε) ℂ} {b b' : Matrix (NegIndex ε) (NegIndex ε) ℂ}

omit [DecidableEq n] in
theorem signBlocks_mul :
    signBlocks ε a b * signBlocks ε a' b' = signBlocks ε (a * a') (b * b') := by
  simp [signBlocks, fromBlocks_multiply]

end

omit [Fintype n] [DecidableEq n] in
/-- A block diagonal matrix depends continuously on its two blocks. -/
@[fun_prop] theorem continuous_signBlocks {X : Type*} [TopologicalSpace X]
    {a : X → Matrix (PosIndex ε) (PosIndex ε) ℂ} {b : X → Matrix (NegIndex ε) (NegIndex ε) ℂ}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x : X ↦ signBlocks ε (a x) (b x) := by
  unfold signBlocks
  fun_prop

end Densities

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
attribute [-instance] _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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
# Flensted-Jensen's integral, analyticity of c_λ and its Casimir eigenvalue

This file studies the coefficient c_λ = `New.HCParam.dsCoeff l`, with `l = 2λ`, on the group
`U(diag ε)`, where `K = U(diag ε) ∩ U(n)`. It proves that c_λ is complex analytic, so defines a
smooth function `New.HCParam.dsCoeffSmooth` in `New.SmoothU`. For a parameter with a gap
(`New.HCParam.HasGap`, assumed in all results listed below), Flensted-Jensen's integral over `K`,
which gives c_λ, does not depend on the admissible block diagonal factor, and c_λ is an
eigenfunction of the Casimir operator of `gl_n`.

## Main definitions and results

* `New.flenstedJensen_eq_of_accretive`, `New.dsCoeff_eq_flenstedJensen`: any block diagonal `a` with
  `a⁻¹ g` accretive (`Matrix.IsAccretive`: `z + zᴴ` positive definite) gives the same value. The
  integrand is a density on the flag variety of `K_ℂ`; polarization makes the integral locally
  constant, and the admissible `a` form a convex set.
* `New.flenstedJensen_eq_integral_of_eq_mul_mul_conjTranspose`,
  `New.dsCoeff_eq_integral_of_eq_mul_mul_conjTranspose`: the value as an integral over `K` for any
  splitting `g = p z qᴴ` with `p`, `q` block diagonal and `z` accretive.
* `New.DiscreteSeries.splitCoeff_triangular_mul_mul_triangular`,
  `New.DiscreteSeries.flenstedJensen_triangular_mul_mul_triangular`: block diagonal triangular
  factors, lower on the left and upper on the right, come out as characters.
* `New.casimir_dsCoeffSmooth`: the function c_λ (`New.HCParam.dsCoeffSmooth`, l = 2λ) on U(diag ε)
  is an eigenfunction of the Casimir operator Σ_{a,b} E_ab E_ba of gl_n, acting by right derivatives
  (`New.rightDeriv`), with eigenvalue `New.HCParam.casimirValue` l = |λ|² − |ρ|². Near a point c_λ
  is an average over k in K = `New.maxCompactU` of functions that are lowest weight vectors of
  weight λ + ρ (highest vectors for the roots positive for −l) in the basis k E_ab k⁻¹ of gl_n, and
  the Casimir operator does not depend on the basis.

Notions from other files:
* `New.USign`: For a vector of signs ε, the unitary group U(J) of the diagonal matrix J=diag(ε).
* `New.SmoothU`: Smooth functions on `U(diag ε)`: the restrictions of the smooth functions on all
  matrices.
* `New.HCParam.HasGap`: the entries of `l = 2λ` are distinct, of the parity of `card n - 1`, and
  those with different signs differ by at least `2h`.
* `New.blockDiagAlg ε`: the matrices that commute with `diag ε`, the block diagonal matrices.

## Relation to the literature

Known; see `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` for sources.
-/

/-!
## Flensted-Jensen's integral and analyticity of the coefficient

Flensted-Jensen's integral `New.HCParam.flenstedJensen l a z` is the integral over
`K = U(diag ε) ∩ U(n)` of `m_Λ(a k) * conj m_Λ(k) / m_{-λ-ρ}(kᴴ z k)`, normalised by `∫ |m_Λ|²`,
where `m_w = New.weightMinors w` is a product of principal minors, `Λ = New.HCParam.lowestKType l`
and `λ + ρ = New.paramAddRho l`. The function `New.HCParam.dsCoeff l g` is its value at
`(a, a⁻¹ g)` with `a = New.blockDiagPart ε g` the block diagonal part of `g`.

For a parameter of some gap the value is the same for every block diagonal `a` with `a⁻¹ g`
accretive: these `a` form a convex set, so it is enough that the derivative in `a` vanishes. Up to
the normalising constant the integral is `I(a, 1)`, where `I = New.HCParam.splittingIntegral l g` is
analytic at each pair `(p, r)` with `r g⁻¹ p` accretive. For a parameter of some gap the integrand
of `I` is a density for the triangular subgroup of `K_ℂ`, so `I(p x, xᴴ r) = I(p, r)` for invertible
block diagonal `x`. Polarization of this invariance shows that the derivative of `I` in `p` vanishes
in the block diagonal directions.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.ComplexOrder _root_.GRHReadable.New.DiscreteSeries _root_.Matrix.Norms.L2Operator _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε}

@[fun_prop]
theorem DiscreteSeries.analyticAt_matrix_inv {s : Matrix n n ℂ} (hs : s.det ≠ 0) :
    AnalyticAt ℂ (·⁻¹) s := by
  obtain ⟨u, rfl⟩ : IsUnit s := (isUnit_iff_isUnit_det s).2 hs.isUnit
  simpa only [funext nonsing_inv_eq_ringInverse] using analyticAt_inverse (𝕜 := ℂ) u

/-! ### Analyticity of the coefficient -/

/-! ### Dominance of the weights -/

/-! ### The splitting integral -/

/-! ### Independence of the splitting -/

/-! ### The coefficient as a holomorphic function on the set of products -/

end New

/-! ## Triangular factors -/

/-! ## c_λ as a smooth function on U(diag ε) -/

/-! ## The Casimir eigenvalue of c_λ -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.AdelicRepresentation
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

/-! ## The space 𝒮(V) and its operators -/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.New.Space _root_.Equiv _root_.GRHReadable.Circle _root_.Circle _root_.Complex
open scoped _root_.Classical

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (x y : n → 𝔸 E)

/-! ### Real and finite coordinates -/

/-- For an adelic vector y, the finite adelic vector with coordinates α⁻¹ times the finite part
of y_i, α the finite idele of the Weil data. -/
abbrev finCoord (i : n) : 𝔸f E := α⁻¹.val * (y i).2

end New

/-! ## Laws of the Weil representation -/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (g : G E s) (x y : n → 𝔸 E) (f f' : 𝒮 V)

/-- Superposition: a bounded linear map `T` from `𝒮 V` to a complex Banach space is determined by
its values on the translates ϱ(y) vac of the vacuum `vacElem`. Specifically, `T f` = ∫ ⟨ϱ(y) vac, f⟩
T(ϱ(y) vac) dy, where ⟨·,·⟩ is `dataInner` and the integral over y ∈ 𝔸^n is taken against
`vacuumMeasure`. That measure is the Haar measure on 𝔸^n given by the product of the normalized
volume on the real coordinates and the lattice measure on the finite coordinates. -/
lemma map_eq_integral_dataInner {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (T : 𝒮 V →L[ℂ] Y) :
    T f = ∫ y : n → 𝔸 E, V.dataInner (V.ϱ y V.vacElem) f • T (V.ϱ y V.vacElem) ∂vacuumMeasure := by
  refine (map_eq_integral f T).trans ?_
  congr with y : 1
  exact congrArg (· • T (V.ϱ y V.vacElem)) (modelInner_heisenbergOp_vacElem y f).symm

/-- Two bounded linear maps from `𝒮 V` to a complex Banach space that agree on `ω g (ϱ y vacElem)`
for one `g` and all adelic `y` are equal. -/
lemma ext_of_vacElem {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {T T' : 𝒮 V →L[ℂ] Y}
    (h_eq : ∀ y : n → 𝔸 E, T (V.ω g (V.ϱ y V.vacElem)) = T' (V.ω g (V.ϱ y V.vacElem))) :
    T = T' := by
  -- After composing with `ω g` the two maps agree on the translates of the vacuum, hence
  -- everywhere by superposition.
  have h_comp : T ∘L V.ω g = T' ∘L V.ω g := by
    ext f
    simp only [V.map_eq_integral_dataInner f (T ∘L V.ω g),
      V.map_eq_integral_dataInner f (T' ∘L V.ω g), ContinuousLinearMap.comp_apply, h_eq]
  ext f
  have h_inverse : V.ω g (V.ω g⁻¹ f) = f := by
    simp [← mul_apply_eq_comp, ← map_mul]
  have h_apply : T (V.ω g (V.ω g⁻¹ f)) = T' (V.ω g (V.ω g⁻¹ f)) :=
    DFunLike.congr_fun h_comp (V.ω g⁻¹ f)
  rwa [h_inverse] at h_apply

end New.Space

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

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.New.Space _root_.Equiv _root_.GRHReadable.Circle _root_.Circle _root_.Complex
open scoped _root_.Classical

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

/-! ### The theta functional of the standard space -/

/-- The standard space `signedSpace E s` has a theta functional θ with θ(ϱ(x)vac) = ∏_i
θ_i(ϱ(x_i)vac) for all x in 𝔸^n. Here θ is a bounded functional on the Heisenberg model
`Model (adelicHeisenberg E s)`, invariant under the rational Heisenberg operators and with mean of
|θ(ϱ(x)vac)|² equal to 1. Also, ϱ(x) = `heisenbergOp x`, vac is the vacuum vector, and
θ_i(ϱ(x_i)vac) = `lineTheta (s i) (x i)` for a chosen theta functional θ_i of the line of sign
s_i. -/
lemma exists_isThetaFunctional_signedSpace :
    ∃ θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ,
      (signedSpace E s).IsThetaFunctional θ ∧
      ∀ x : n → 𝔸 E, θ (heisenbergOp x IsVacuum.vacElem) = ∏ i : n, lineTheta (s i) (x i) := by
  -- Take any theta functional θ. The identity θ(f) conj θ(f') = ∑_γ ⟨f', ϱ(γ) f⟩
  -- (`hasSum_modelInner`) factors over the coordinates, so θ(ϱ(x) vac) is proportional to the
  -- product; rescale θ by a factor of modulus 1.
  obtain ⟨θ, h_inv, h_mean⟩ := (signedSpace E s).exists_isThetaFunctional
  let a (x : n → 𝔸 E) : ℂ := θ (heisenbergOp x IsVacuum.vacElem)
  -- On the line of sign `s i`: `v i x = ϱ(x) vacElem`, and `t i x y γ = 1 * ⟨v i y, ϱ(γ) (v i x)⟩`
  -- is the term of the series, the factor `1` being the mean that normalises a theta functional.
  let v (i : n) (x : 𝔸 E) : Model (adelicHeisenberg E fun _ : Unit ↦ s i) :=
    heisenbergOp (fun () ↦ x) IsVacuum.vacElem
  let t (i : n) (x y : 𝔸 E) (γ : E) : ℂ :=
    1 *
      modelInner (v i y) (heisenbergOp ((signedSpace E fun _ : Unit ↦ s i).vecAtPoint fun _ ↦ γ)
        (v i x))
  have h_line (i : n) (x y : 𝔸 E) :
      HasSum (t i x y) (lineTheta (s i) x * star (lineTheta (s i) y)) := by
    obtain ⟨h_inv₁, h_mean₁⟩ :=
      (signedSpace E fun _ : Unit ↦ s i).exists_isThetaFunctional.choose_spec
    exact (piUnique _).symm.hasSum_iff.mpr
      (h_inv₁.hasSum_modelInner h_inv₁ h_mean₁ (v i y) (v i x))
  -- The term of the series of θ at `γ : n → E` is the product of the terms at the `γ i`.
  have h_term (x y : n → 𝔸 E) (γ : n → E) :
      ∏ i, t i (x i) (y i) (γ i) =
        1 * modelInner (H := adelicHeisenberg E s) (heisenbergOp y IsVacuum.vacElem)
          (heisenbergOp ((signedSpace E s).vecAtPoint γ) (heisenbergOp x IsVacuum.vacElem)) := by
    simp [t, v, adelicHeisenberg_beta_eq_prod (s := s), vacuumFn_eq_prod (n := n), signedSpace,
      ← map_inv, vecAtPoint, Rep.mul, prod_mul_distrib, mulVec_diagonal, Pi.smul_def, Pi.add_def,
      Pi.sub_def, Function.comp_def, smul_eq_mul]
  have h_all (x y : n → 𝔸 E) :
      HasSum (fun γ : n → E ↦ ∏ i, t i (x i) (y i) (γ i)) (a x * star (a y)) :=
    (h_inv.hasSum_modelInner h_inv h_mean (heisenbergOp y IsVacuum.vacElem)
      (heisenbergOp x IsVacuum.vacElem)).congr_fun (h_term x y)
  let P (x : n → 𝔸 E) : ℂ := ∏ i, lineTheta (s i) (x i)
  -- Compare the two sums along the boxes Fⁿ, F a finite subset of E.
  have h_prod_eq (x y : n → 𝔸 E) : P x * star (P y) = a x * star (a y) := by
    have h_box : Tendsto (fun F : Finset E ↦ Fintype.piFinset fun _ : n ↦ F) atTop atTop :=
      tendsto_atTop_finset_of_monotone
        (fun F G h_le ↦ Fintype.piFinset_subset _ _ fun _ ↦ h_le) fun γ ↦ ⟨univ.image γ, by simp⟩
    -- Along the boxes, the partial sums of the series of `θ` are products of those of the lines.
    have h_lim_lines : Tendsto (fun F : Finset E ↦ ∏ i, ∑ γ ∈ F, t i (x i) (y i) γ) atTop
        (nhds (∏ i, lineTheta (s i) (x i) * star (lineTheta (s i) (y i)))) :=
      tendsto_finsetProd _ fun i _ ↦ h_line i (x i) (y i)
    have h_lim_boxes : Tendsto (fun F : Finset E ↦ ∏ i, ∑ γ ∈ F, t i (x i) (y i) γ) atTop
        (nhds (a x * star (a y))) :=
      .congr (fun F ↦ sum_prod_piFinset F _) ((h_all x y).comp h_box)
    simpa [P, prod_mul_distrib] using tendsto_nhds_unique h_lim_lines h_lim_boxes
  -- As |a|² has mean 1, a does not vanish identically.
  obtain ⟨y, hy⟩ : ∃ y : n → 𝔸 E, a y ≠ 0 := by
    by_contra! h_zero
    simp_all [a]
  -- By `h_prod_eq`, c = P(y) / a(y) has modulus one (take x = y) and c · a(x) = P(x).
  let c : ℂ := P y / a y
  have hc_norm : c * star c = 1 := by
    rw [star_div₀, div_mul_div_comm, h_prod_eq, div_self (mul_ne_zero hy (star_ne_zero.mpr hy))]
  have hc_mul (x : n → 𝔸 E) : c * a x = P x := by
    -- From `h_prod_eq x y` and `h_prod_eq y y`, dividing by `star (a y) ≠ 0`.
    grind [h_prod_eq x y, h_prod_eq y y, star_ne_zero.mpr hy]
  refine ⟨c • θ, ⟨fun γ hγ f ↦ by simp [h_inv γ hγ f], ?_⟩, hc_mul⟩
  -- |c · a|² = |a|², which has mean 1.
  have h_norm (x : n → 𝔸 E) : c * a x * star (c * a x) = a x * star (a x) := by
    rw [star_mul', mul_mul_mul_comm, hc_norm, one_mul]
  exact (congrArg _ (funext h_norm)).trans h_mean

variable {n' : Type _} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}

namespace Space

/-! ### The choice of the theta functional of `V` -/

/-- The functional θ₀ = θ_s ∘ ω(g) on 𝒮(V), where θ_s is the theta functional of the standard space
of signs s chosen in `New.exists_isThetaFunctional_signedSpace`, and g is a chosen element carrying
the rational vectors of V to those of the standard space. Such a g exists by Landherr's theorem
(`New.Space.exists_mapsTo_ratVectors`), so the second branch of the definition does not occur. -/
def rawTheta : 𝒮 V →L[ℂ] ℂ :=
  if h : ∃ g : G E s, ∀ γ ∈ V.ratVectors, G.adeleMatrix g *ᵥ γ ∈ (signedSpace E s).ratVectors then
    exists_isThetaFunctional_signedSpace.choose ∘L V.ω h.choose
  else
    V.exists_isThetaFunctional.choose

/-- The theta functional of `V`. It equals `New.Space.rawTheta` (`New.Space.theta_eq_rawTheta`),
since `ϱ 0` is the identity. The factor `ϱ 0` makes `V.θ f = f 0` hold by definition, where
`f x = V.rawTheta (ϱ x f)` is the theta function of `f`. -/
def θ : 𝒮 V →L[ℂ] ℂ := V.rawTheta ∘L V.ϱ 0

/-- The functional `V.rawTheta` is a theta functional of `V`: it is invariant under the rational
points, and |θ(ϱ(x)vac)|² has mean 1 over adelic vectors x modulo these. -/
lemma isThetaFunctional_rawTheta : V.IsThetaFunctional V.rawTheta := by
  -- In the second branch of the definition, `rawTheta` is a theta functional by choice.
  refine dite_mem (s := {θ | V.IsThetaFunctional θ}).2
    ⟨fun h_move ↦ ?_, fun _ ↦ V.exists_isThetaFunctional.choose_spec⟩
  have h_constSMul : ContinuousConstSMul (G E s) (n → 𝔸 E) := ContinuousSMul.continuousConstSMul
  -- Transport the standard theta functional along the chosen g, which acts by ω(g) on data and
  -- by its matrix on adelic vectors. As ω(g) keeps inner products, the image of the vacuum has
  -- inner square one.
  obtain ⟨h_std, -⟩ := (exists_isThetaFunctional_signedSpace (E := E) (s := s)).choose_spec
  let φ : (n → 𝔸 E) ≃ₜ+ (n → 𝔸 E) := .mk' (.smul h_move.choose) (by simp)
  have h_norm : modelInner (weilRep adelicAction h_move.choose IsVacuum.vacElem)
      (weilRep adelicAction h_move.choose IsVacuum.vacElem) = 1 := by simp [vacuumFn]
  exact h_std.comp (φ := φ) _ _ h_move.choose_spec (weilRep_heisenbergOp adelicAction _) h_norm

/-- A vector `f` is read as its theta function: `f x` is θ(ϱ(x) f). -/
instance instFunLike𝒮Forall𝔸Complex : FunLike (𝒮 V) (n → 𝔸 E) ℂ where
  coe f x := V.rawTheta (V.ϱ x f)
  coe_injective := V.isThetaFunctional_rawTheta.injective_apply_heisenbergOp

/-! ### Local operators -/

end Space

end New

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

/-- The value of `f : 𝒮 V` at an adelic vector `x` is its theta function at `x`: the theta
functional `V.rawTheta` (see `New.Space.rawTheta`) applied to the Heisenberg translate `V.ϱ x f`. -/
lemma apply_eq_rawTheta : f x = V.rawTheta (V.ϱ x f) := rfl

/-- The theta function of a translate: `(ϱ y f) x = β x y * f (x + y)`. -/
lemma rho_apply : V.ϱ y f x = (adelicHeisenberg E s).β x y * f (x + y) := by
  -- The value `f x` is `V.rawTheta (V.ϱ x f)`; apply `V.rawTheta` to the Heisenberg relation.
  have h_mul : V.ϱ x (V.ϱ y f) = (adelicHeisenberg E s).β x y • V.ϱ (x + y) f :=
    V.heisenbergRep.mul x y f
  simp only [apply_eq_rawTheta, h_mul, map_smul, smul_eq_mul]

lemma theta_apply : V.θ f = f 0 := rfl

lemma add_apply : (f + f') x = f x + f' x := map_add (V.rawTheta ∘L V.ϱ x) f f'

lemma smul_apply : (c • f) x = c * f x := map_smul (V.rawTheta ∘L V.ϱ x) c f

lemma zero_apply : (0 : 𝒮 V) x = 0 := map_zero (V.rawTheta ∘L V.ϱ x)

@[ext]
lemma data_ext {f f' : 𝒮 V} : (∀ x : n → 𝔸 E, f x = f' x) → f = f' := DFunLike.ext f f'

attribute [simp] rho_apply theta_apply add_apply smul_apply zero_apply

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.PolynomialVectors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The Fock vectors v_P of the polynomials P are dense in the Fock space with signs ε. -/
lemma denseRange_polyVector : DenseRange (polyVector ε) := by
  -- The closure `V` of the range holds every translate of the vacuum: its moments `fockMoment N`
  -- are finite, so `exists_tendsto_fockMoment` approximates it by vectors `polyVector ε (P n)`,
  -- and `fockMoment 0` is the norm.
  let V : ClosedSubmodule ℂ (fockSpace ε) := (LinearMap.range (polyVector ε)).closure
  -- found by instance search for the quotient by `V` below
  have V_closed : IsClosed (V : Set (fockSpace ε)) := V.isClosed'
  have translate_mem (y : ι → ℂ) : realHeisenbergOp y vacVector ∈ V := by
    have h_rapid : Exchange.IsSchwartzVector (realHeisenbergOp y vacVector : fockSpace ε) := fun N ↦
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (isSchwartzVector_vacVector N))
        (fockMoment_realHeisenbergOp_le N vacVector y)
    obtain ⟨P, hP⟩ := exists_tendsto_fockMoment h_rapid
    have h_tendsto : Filter.Tendsto (fun n : ℕ ↦ polyVector ε (P n)) Filter.atTop
        (nhds (realHeisenbergOp y vacVector)) := by
      simpa [fockMoment_zero, enorm_sub_rev, tendsto_iff_enorm_sub_tendsto_zero] using hP 0
    exact mem_closure_of_tendsto h_tendsto (by simp)
  -- A bounded map is determined by its values on these translates (`hom_ext`), so the quotient
  -- map by `V` vanishes.
  have quot_zero : V.mkQL = 0 := hom_ext fun y ↦ by simpa using translate_mem y
  exact fun v ↦ V.ker_mkQ.le (show V.mkQL v = 0 by simp [quot_zero])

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
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable {n}

variable {S} (g : Gf E n) (hS : S.IsConjDisjoint) {Φ Ψ : (n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat S Ψ]

omit [IsCMField E] [DecidableEq n] in
lemma isOpen_integralBox : (integralBox n S).IsOpen := isOpen_stdLattice.preimage (by continuity)

end

attribute [local grind] IsSchwartzBruhat

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]
  (S : Set (FinPlace E)) (g : Gf E n) (hS : S.IsConjDisjoint) {Ψ : (n → 𝔸f E) → ℂ}
  [hΨ : IsSchwartzBruhat S Ψ]

/-! ### The Schrödinger model -/

/-- The Schrödinger model at the places of `S`: the vector `y` acts on functions by
`Ψ ↦ (x ↦ selfDualAddChar E (½ y* (2 x + y)_S) * Ψ (x + y))`, where `z_S = idem S • z` is the part
of `z` at `S`. -/
def schrodingerAct [WeilData E] (y : n → 𝔸f E) : Module.End ℂ ((n → 𝔸f E) → ℂ) :=
  LinearMap.pi fun x ↦ selfDualAddChar E (half * star y ⬝ᵥ idem S • (x + (x + y))) • LinearMap.proj
    (x + y)

omit [DecidableEq n] in
/-- The value of the Schrödinger operator of `y` on `f` at `x`. -/
lemma schrodingerAct_apply [WeilData E] (y x : n → 𝔸f E) (f : (n → 𝔸f E) → ℂ) :
    schrodingerAct S y f x = selfDualAddChar E (half * star y ⬝ᵥ idem S • (x + (x + y))) * f
      (x + y) :=
  rfl

/-- The linear map sending finitely supported coefficients c_y to the function ∑ c_y
`New.schrodingerAct` S y applied to the indicator of vectors integral on S. -/
abbrev schrodingerCombination [WeilData E] : ((n → 𝔸f E) →₀ ℂ) →ₗ[ℂ] (n → 𝔸f E) → ℂ :=
  Finsupp.lift ((n → 𝔸f E) → ℂ) ℂ (n → 𝔸f E) (schrodingerAct S · (boxIndicator n S))

/-- The inner product ∫ conj(Ψ) Ψ′ over the finite adelic vectors integral off S, for the Haar
measure giving Ô^n mass one. -/
def localInner (Ψ Ψ' : (n → 𝔸f E) → ℂ) : ℂ :=
  ∫ x : n → 𝔸f E in integralBox n Sᶜ, conj (Ψ x) * Ψ' x ∂latticeMeasure E n

variable {S}

omit [Fintype n] [DecidableEq n] in
/-- A vector integral off `S` and integral on `S` is integral everywhere. -/
lemma integralBox_compl_inter :
    SetLike.coe (integralBox n Sᶜ) ∩ integralBox n S = stdLattice E n := by
  grind [mem_integralBox, mem_stdLattice, mem_Ô, SetLike.mem_coe, idem_mul_mem_Ô]

lemma isLocallyConstant_selfDualAddChar [WeilData E] : IsLocallyConstant (selfDualAddChar E) := by
  -- `selfDualAddChar E` is invariant under translation by the elements of `Ô E`, a neighbourhood of
  -- `0`.
  refine isLocallyConstant_of_eventually_add ((isOpen_Ô.eventually_mem (zero_mem _)).mono ?_)
  simp_all [map_add_eq_mul, selfDualAddChar_eq_one_of_mem]

open scoped _root_.Classical in
/-- The indicator of the vectors integral at every place of `S` is Schwartz–Bruhat above `S`. -/
instance isSchwartzBruhat_boxIndicator : IsSchwartzBruhat S (boxIndicator n S) where
  idem_smul := by simp [integralBox, smul_smul, idem_mul_self]
  -- The box is an open subgroup, hence also closed.
  locally_constant :=
    (LocallyConstant.charFn ℂ (isClopen ⟨integralBox n S, isOpen_integralBox⟩)).isLocallyConstant
  -- Where the box function is not zero, the part at `S` lies in the lattice.
  compact_support := ⟨stdLattice E n, isCompact_stdLattice, by simp [integralBox]⟩

namespace IsSchwartzBruhat

section

omit [DecidableEq n]

/-- Let `Ψ` be Schwartz–Bruhat above `S` (instance `hΨ`), `A` a matrix with a left inverse `B`
(`B A y = y` for all `y`), and `y` a vector. Then `x ↦ Ψ (A x + y)` is
Schwartz–Bruhat above `S`. -/
lemma comp {m : Type*} [Fintype m] {A : Matrix n m (𝔸f E)} (B : Matrix m n (𝔸f E))
    (h_left_inv : ∀ y : m → 𝔸f E, B *ᵥ A *ᵥ y = y) (y : n → 𝔸f E) :
    IsSchwartzBruhat S fun x : m → 𝔸f E ↦ Ψ (A *ᵥ x + y) := by
  -- The image of the compact set for `Ψ` under `z ↦ B (z - idem S • y)` serves.
  obtain ⟨C, hC, h_supp⟩ : ∃ C : Set (n → 𝔸f E), IsCompact C ∧
      ∀ x : n → 𝔸f E, Ψ x ≠ 0 → idem S • x ∈ C := hΨ.compact_support
  have h_smul (x : m → 𝔸f E) : A *ᵥ (idem S • x) + idem S • y = idem S • (A *ᵥ x + y) := by
    rw [mulVec_smul, smul_add]
  have h_cont : Continuous fun z : n → 𝔸f E ↦ B *ᵥ (z - idem S • y) := by fun_prop
  refine ⟨fun x ↦ ?_, hΨ.locally_constant.comp_continuous (by fun_prop),
    (fun z ↦ B *ᵥ (z - idem S • y)) '' C, hC.image h_cont, ?_⟩
  · -- Both arguments of `Ψ` have the same part at `S`.
    have h_part : idem S • (A *ᵥ (idem S • x) + y) = idem S • (A *ᵥ x + y) := by
      rw [← h_smul (idem S • x), ← h_smul x, smul_smul, idem_mul_self]
    rw [← hΨ.idem_smul (A *ᵥ (idem S • x) + y), h_part, hΨ.idem_smul]
  · intro x hx
    refine ⟨idem S • (A *ᵥ x + y), h_supp _ hx, ?_⟩
    simp only [← h_smul, add_sub_cancel_right, h_left_inv]

/-- A translate of a Schwartz–Bruhat function above `S` is Schwartz–Bruhat above `S`. -/
instance comp_add (y : n → 𝔸f E) : IsSchwartzBruhat S fun x : n → 𝔸f E ↦ Ψ (x + y) := by
  simpa using comp (A := diagonal 1) 1 (by simp) y

open scoped _root_.Pointwise in
/-- For `Ψ` Schwartz–Bruhat above `S` (instance `hΨ`) and a continuous `F`, the product `F Ψ` is
integrable on the vectors integral off `S`, for the measure `New.latticeMeasure` that gives `Ô^n`
mass one. -/
lemma integrableOn_mul {F : (n → 𝔸f E) → ℂ} (hF : Continuous F) :
    IntegrableOn (fun x : n → 𝔸f E ↦ F x * Ψ x) (integralBox n Sᶜ) (latticeMeasure E n) := by
  -- On `integralBox n Sᶜ` the support of `F Ψ` lies in the compact set `C + stdLattice E n`, on
  -- which the continuous function `F Ψ` is integrable.
  obtain ⟨C, hC, h_supp⟩ : ∃ C : Set (n → 𝔸f E), IsCompact C ∧
      ∀ x : n → 𝔸f E, Ψ x ≠ 0 → idem S • x ∈ C := hΨ.compact_support
  have h_int : IntegrableOn (fun x : n → 𝔸f E ↦ F x * Ψ x) (C + (stdLattice E n : Set (n → 𝔸f E)))
      (latticeMeasure E n) :=
    (hC.add isCompact_stdLattice).integrableOn _ (hF.mul hΨ.locally_constant.continuous)
  have h_subset : (integralBox n Sᶜ : Set (n → 𝔸f E)) ∩ Function.support (fun x ↦ F x * Ψ x) ⊆
      C + (stdLattice E n : Set (n → 𝔸f E)) := by
    rintro x ⟨hx_box, hx⟩
    -- `x` is its part at `S`, in `C`, plus its part off `S`, in the lattice.
    have h_split : idem S • x + idem Sᶜ • x = x := by aesop (add simp idem_apply)
    exact ⟨idem S • x, h_supp x (right_ne_zero_of_mul hx), idem Sᶜ • x, hx_box, h_split⟩
  exact .of_inter_support isOpen_integralBox.measurableSet (h_int.mono_set h_subset)

end

end IsSchwartzBruhat

include hS in
/-- For `S` disjoint from its conjugate (hypothesis `hS`), the idempotents of `S` and of `S̄` have
product zero. -/
lemma idem_mul_star : idem S * star (idem S) = 0 := by aesop (add simp [disjoint_left, idem_apply])

include hS in
/-- For `S` disjoint from its conjugate (hypothesis `hS`), the idempotent of `S ∪ S̄` is the sum of
those of `S` and of `S̄`. -/
lemma idem_conjClosure_eq_add_star : idem S.conjClosure = idem S + star (idem S) := by
  aesop (add simp [disjoint_left, idem_apply])

variable [WeilData E]

section

omit [DecidableEq n]

include hS in
/-- For `S` disjoint from its conjugate (hypothesis `hS`), the operator of `y`, corrected by the
semicharacter `semichar` of the part of `y` at `S ∪ S̄`, sends `Ψ` to
`x ↦ selfDualAddChar E (y* (x + c₀ y)_S) * Ψ (x + y)`, where `c₀ = traceOneAdele` and
`z_S = idem S • z`. -/
lemma semichar_smul_schrodingerAct (y : n → 𝔸f E) (Ψ : (n → 𝔸f E) → ℂ) :
    semichar (idem S.conjClosure • y) • schrodingerAct S y Ψ =
      fun x : n → 𝔸f E ↦
        selfDualAddChar E (star y ⬝ᵥ idem S • (x + (traceOneAdele : 𝔸f E) • y)) * Ψ (x + y) := by
  -- The two exponents on the left add up to the exponent on the right plus `t + star t`, which
  -- `selfDualAddChar E` kills.
  ext x
  set t : 𝔸f E := star (traceOneAdele : 𝔸f E) * half * idem S ^ 2 * star y ⬝ᵥ y with ht
  have h_exp :
      (traceOneAdele : 𝔸f E) * half * star (idem S.conjClosure • y) ⬝ᵥ idem S.conjClosure • y +
          half * star y ⬝ᵥ idem S • (x + (x + y)) =
        star y ⬝ᵥ idem S • (x + (traceOneAdele : 𝔸f E) • y) + (t + star t) + 0 := by
    -- Expand in `e = idem S`, `c₀`, `half` and the pairings `y* y`, `y* x`; the identity
    -- holds since `e * e = e`, `e * star e = 0`, `c₀ + star c₀ = 1`, `2 * half = 1` and `y* y`
    -- is self-adjoint.
    rw [ht, idem_conjClosure_eq_add_star hS]
    simp only [star_smul, star_add, star_star, star_mul, star_pow, star_half, smul_dotProduct,
      dotProduct_smul, add_dotProduct, dotProduct_add, add_smul, smul_add, smul_eq_mul]
    linear_combination
      (traceOneAdele * idem S * (star y ⬝ᵥ y) + idem S * (star y ⬝ᵥ x)) * two_mul_half (E := E) -
        (half * idem S * (star y ⬝ᵥ y)) * traceOneAdele_add_star (E := E) -
        (traceOneAdele * half * star (idem S) ^ 2) * (Matrix.star_dotProduct y y).symm +
        ((traceOneAdele * half - star traceOneAdele * half) * (star y ⬝ᵥ y)) * idem_mul_self S +
        (2 * traceOneAdele * half * (star y ⬝ᵥ y)) * idem_mul_star hS
  rw [Pi.smul_apply, schrodingerAct_apply, smul_eq_mul, ← mul_assoc, semichar, ← map_add_eq_mul,
    selfDualAddChar_congr t (zero_mem _) h_exp]

include hS in
/-- For `S` disjoint from its conjugate (hypothesis `hS`) and `y` integral on `S ∪ S̄`, the operator
of `y`, corrected by the semicharacter `semichar` of the part of `y` at `S ∪ S̄`, fixes the box
function. -/
lemma schrodingerAct_boxIndicator {y : n → 𝔸f E} (hy : y ∈ integralBox n S.conjClosure) :
    semichar (idem S.conjClosure • y) • schrodingerAct S y (boxIndicator n S) =
      boxIndicator n S := by
  classical
  -- Translation by `y` preserves the box, and on the box the phase of
  -- `semichar_smul_schrodingerAct` is `selfDualAddChar E` of an integral element.
  have h_idem : star (idem S.conjClosure) * idem S = idem S := by
    simp [idem_conjClosure_eq_add_star hS, mul_add, idem_mul_self, mul_comm _ (idem S),
      idem_mul_star hS]
  have hyS : idem S • y ∈ stdLattice E n := by
    simpa [idem_conjClosure_eq_add_star hS, idem_mul_star hS, smul_smul, mul_add,
      idem_mul_self] using smul_mem_stdLattice (idem_mem_Ô S) hy
  have h_phase (x : n → 𝔸f E) (hx : idem S • x ∈ stdLattice E n) :
      selfDualAddChar E (star y ⬝ᵥ idem S • (x + (traceOneAdele : 𝔸f E) • y)) = 1 := by
    have h_vec : idem S • (x + (traceOneAdele : 𝔸f E) • y) ∈ stdLattice E n := by
      rw [smul_add, smul_comm]
      exact add_mem hx (smul_mem_stdLattice traceOneAdele_mem hyS)
    have h_int : star (idem S.conjClosure • y) ⬝ᵥ idem S • (x + (traceOneAdele : 𝔸f E) • y) ∈
        Ô E := star_dotProduct_mem h_vec hy
    rw [star_smul, smul_dotProduct, ← dotProduct_smul, smul_smul, h_idem] at h_int
    exact selfDualAddChar_eq_one_of_mem h_int
  rw [semichar_smul_schrodingerAct hS]
  ext x
  have h_box : x + y ∈ integralBox n S ↔ x ∈ integralBox n S := by
    simp [integralBox, smul_add, add_mem_cancel_right hyS]
  by_cases hx : x ∈ integralBox n S
  · simp only [boxIndicator_apply, h_box, hx, ↓reduceIte, mul_one, h_phase x hx]
  · simp [h_box, hx]

end

namespace IsSchwartzBruhat

include hS in
/-- The Schrödinger operators keep the Schwartz–Bruhat functions above `S`. -/
instance instCoeEndComplexForallForall𝔸fSchrodingerAct (y : n → 𝔸f E) : IsSchwartzBruhat S (schrodingerAct S y Ψ) := by
  -- `schrodingerAct S y Ψ` is the translate of `Ψ` by `y` times a locally constant function.
  have h_add : IsSchwartzBruhat S fun x : n → 𝔸f E ↦ Ψ (x + y) := hΨ.comp_add y
  refine ⟨?_, (isLocallyConstant_selfDualAddChar.comp_continuous (by fun_prop)).mul
    h_add.locally_constant, ?_⟩
  · intro x
    -- The phase and `Ψ` only see the part of `x` at `S`.
    have h_vec : idem S • (idem S • x + (idem S • x + y)) = idem S • (x + (x + y)) := by
      simp only [smul_add, smul_smul, idem_mul_self]
    rw [schrodingerAct_apply, schrodingerAct_apply, h_vec, ← hΨ.idem_smul,
      ← hΨ.idem_smul (x + y)]
    simp only [smul_add, smul_smul, idem_mul_self]
  · simp only [schrodingerAct_apply]
    -- Where the product is not zero, `Ψ (x + y)` is not zero.
    obtain ⟨C, hC, h_supp⟩ := h_add.compact_support
    exact ⟨C, hC, fun x hx ↦ h_supp x (right_ne_zero_of_mul hx)⟩

/-! ### Translates of the box function span -/

end IsSchwartzBruhat

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.VacuumProjections
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- On the real factor of the splitting `adelicSum E s` of adelic vectors into real coordinates (in
ℂ, indexed by infinite place × coordinate) and finite coordinates (n → 𝔸f E), the Heisenberg
representation acts at a real vector `y` by `ϱ (realVec y)`. -/
@[simp]
lemma heisenbergRep_left_rho (y : NumberField.InfinitePlace E × n → ℂ) :
    (V.heisenbergRep.left (adelicSum E s)).ρ y = V.ϱ (realVec y) := by
  simp [left]

/-- On the finite factor of the splitting `adelicSum E s`, the Heisenberg representation acts at a
finite vector `y` by `ϱ (finVec y)`. -/
lemma heisenbergRep_right_rho (y : n → 𝔸f E) :
    (V.heisenbergRep.right (adelicSum E s)).ρ y = V.ϱ (finVec y) :=
  -- The embedding of `(0, y)` has real part `0` and the finite part of `finVec y`.
  congrArg V.ϱ (funext fun _ ↦ Prod.ext (mul_zero _) rfl)

/-- Two Heisenberg operators at finite vectors compose to the operator at the sum, times the
character value `selfDualAddChar E (half * star y ⬝ᵥ x)`. -/
lemma rho_finVec_rho_finVec (x y : n → 𝔸f E) (f : 𝒮 V) :
    V.ϱ (finVec x) (V.ϱ (finVec y) f) =
      selfDualAddChar E (half * star y ⬝ᵥ x) • V.ϱ (finVec (x + y)) f := by
  simp [← heisenbergRep_right_rho, stdLattice.finHeisenberg, mul]

/-- The normalised finite operators `finHeisenbergOp` compose to the operator at the sum, times the
character value `selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x)`. -/
lemma finHeisenbergOp_finHeisenbergOp (x y : n → 𝔸f E) (f : 𝒮 V) :
    V.finHeisenbergOp x (V.finHeisenbergOp y f) =
      selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) • V.finHeisenbergOp (x + y) f := by
  -- Compose with `rho_finVec_rho_finVec`; the scalars agree by `semichar_add`.
  have h_scalar : semichar y * (semichar x * selfDualAddChar E (half * star y ⬝ᵥ x)) =
      selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) * semichar (x + y) := by
    rw [← semichar_add]
    ac_rfl
  simp only [finHeisenbergOp, _root_.smul_apply, map_smul, rho_finVec_rho_finVec,
    smul_smul,
    h_scalar]

/-- The operator `finHeisenbergOp x` preserves the inner product `dataInner` of `𝒮 V`. -/
lemma dataInner_finHeisenbergOp (x : n → 𝔸f E) (f f' : 𝒮 V) :
    V.dataInner (V.finHeisenbergOp x f) (V.finHeisenbergOp x f') = V.dataInner f f' := by
  simp [semichar, selfDualAddChar_apply, ← coe_inv_eq_conj, finHeisenbergOp]

omit [DecidableEq n] in
/-- The scalar `semichar x` that normalises `finHeisenbergOp x` is a value in the unit circle, so it
is not zero. -/
@[simp]
lemma semichar_ne_zero (x : n → 𝔸f E) : semichar x ≠ 0 := coe_ne_zero _

/-- Two Heisenberg operators commute up to the square of the bicharacter `β` of the adelic
Heisenberg group. -/
lemma rho_swap (x y : n → 𝔸 E) (f : 𝒮 V) :
    V.ϱ x (V.ϱ y f) = (adelicHeisenberg E s).β x y ^ 2 • V.ϱ y (V.ϱ x f) := by
  -- Both sides are multiples of `V.ϱ (x + y) f`, and `β x y * β y x = 1`.
  simp [add_comm, sq, mul_assoc, mul, smul_smul]

/-- A Heisenberg operator at a vector `y` with zero real part commutes with `integrated v`. -/
lemma rho_integrated {y : n → 𝔸 E} (hy : ∀ i : n, (y i).fst = 0) :
    V.ϱ y (V.integrated v f) = V.integrated v (V.ϱ y f) := by
  -- `ϱ y` commutes with the operators of real vectors, as the real part of `y` is zero.
  apply map_integrated
  intro z u
  simp_all [left, adelicHeisenberg, dotProduct, add_comm, stdAddChar, stdForm, realVec, mul,
    mulVec_diagonal, fst_sum, snd_sum]

/-- Acting on the Fock vector by the real Heisenberg operator at `y` is acting on `integrated v f`
by `ϱ (realVec y)`. -/
lemma integrated_realHeisenbergOp (y : NumberField.InfinitePlace E × n → ℂ)
    (v : Model (realHeisenberg (realSigns E s))) (f : 𝒮 V) :
    V.integrated (realHeisenbergOp y v) f = V.ϱ (realVec y) (V.integrated v f) := by
  simp [integrated]

/-- For `v` in the Fock space and `f` in 𝒮(V), `integrated v f` is the vector v ⊗ f = ∫ v(x) ϱ(x)f
dx, with x running over real vectors in Fock coordinates. The Heisenberg operator ϱ(y) of an adelic
vector `y` acts on it factor by factor:
ϱ(y)(v ⊗ f) = (`realHeisenbergOp (realCoord y)` v) ⊗ ϱ(0, y.snd) f. So the real coordinates
`realCoord y` act on `v` by the Fock Heisenberg operator, and the finite part of `y` acts on `f`. -/
lemma rho_integrated_realCoord (y : n → 𝔸 E) (v : Model (realHeisenberg (realSigns E s)))
    (f : 𝒮 V) :
    V.ϱ y (V.integrated v f) =
      V.integrated (realHeisenbergOp (realCoord y) v) (V.ϱ (fun i : n ↦ (0, (y i).snd)) f) := by
  rw [integrated_realHeisenbergOp, ← rho_integrated, mul, realVec_realCoord_add]
  · -- The bicharacter of the real vector `realVec (realCoord y)` and the finite vector is `1`.
    simp [adelicHeisenberg, dotProduct, stdAddChar, stdForm, mulVec_diagonal, fst_sum, snd_sum,
      realVec]
  · exact fun i ↦ rfl

/-- A Heisenberg operator ϱ(y) acts on v ⊗ f through another real datum w and the finite operator
ϱ_f(α⁻¹y_f); the datum w does not depend on f. -/
lemma exists_rho_integrated_eq (y : n → 𝔸 E) (v : Model (realHeisenberg (realSigns E s))) :
    ∃ w : Model (realHeisenberg (realSigns E s)), ∀ f : 𝒮 V,
      V.ϱ y (V.integrated v f) = V.integrated w (V.finHeisenbergOp (finCoord y) f) := by
  refine ⟨(semichar (finCoord y))⁻¹ • realHeisenbergOp (realCoord y) v, fun f ↦ ?_⟩
  simp [rho_integrated_realCoord, finVec.eq_unfold, finHeisenbergOp]

omit [Fintype n] [DecidableEq n] in
/-- A matrix over `𝔸 E` acts on the vector `finVec y` of finite adeles through its finite
components. -/
lemma _root_.GRHReadable.New.mulVec_finVec {n₁ : Type*} [Fintype n₁] (m : Matrix n n₁ (𝔸 E)) (y : n₁ → 𝔸f E) :
    m *ᵥ finVec y = finVec ((m.map fun a : 𝔸 E ↦ a.snd) *ᵥ y) := by
  ext i <;> simp [mulVec_eq_sum, Finset.mul_sum, mul_assoc, finVec, fst_sum, snd_sum]

omit [WeilData E] in
/-- The finite components of the matrix of `g : G E s` form the matrix of its finite part. -/
lemma adeleMatrix_map_snd (g : G E s) :
    (g.adeleMatrix.map fun a : 𝔸 E ↦ a.snd) = (g.snd : Matrix n n (𝔸f E)) :=
  rfl

/-- The Weil representation intertwines the finite Heisenberg operators:
`ω g ∘ finHeisenbergOp x = finHeisenbergOp (g_f x) ∘ ω g`, where `g_f = g.snd` is the finite
component. -/
@[simp]
lemma omega_finHeisenbergOp (g : G E s) (x : n → 𝔸f E) (f : 𝒮 V) :
    V.ω g (V.finHeisenbergOp x f) = V.finHeisenbergOp (g.snd *ᵥ x) (V.ω g f) := by
  simp [semichar, mulVec_finVec, finHeisenbergOp, omega_rho, adeleMatrix_map_snd]

omit [WeilData E] in
@[simp]
lemma idem_univ : idem univ = (1 : 𝔸f E) := by aesop

omit [WeilData E] in
/-- If the finite unitary `g` lies in `GL_n(O_w)` at every place `w` of `S`, then `g x` lies in
`integralBox n S`, the vectors that are integral at the places of `S`, exactly when `x` does. -/
lemma _root_.GRHReadable.New.Gf.mulVec_mem_integralBox (g : Gf E n)
    (hg : ∀ w ∈ S, Gf.atPlace w g ∈ localIntGL n w) {x : n → 𝔸f E} :
    (g : Matrix n n (𝔸f E)) *ᵥ x ∈ integralBox n S ↔ x ∈ integralBox n S := by
  -- Membership of `integralBox n S` is a condition at each place of `S`, where `g` is integral.
  -- At a place `w`, integral vectors and the matrix of `atPlace w g` unfold as follows, so that
  -- `simp` brings the fact below into the goal's form, place by place.
  have h_int (w : FinPlace E) (y : n → LocField w) :
      y ∈ intVectors (LocInt w).toSubring n ↔ ∀ i, y i ∈ LocInt w := Iff.rfl
  have h_mat (w : FinPlace E) : ((Gf.atPlace w g : GL n (LocField w)) : Matrix n n (LocField w)) =
      (g : Matrix n n (𝔸f E)).map (evalAt w) := rfl
  simpa [@forall_comm n, ← evalAt_apply, RingHom.map_mulVec, mem_integralBox, idem_mul_mem_Ô,
    h_int, h_mat, mem_LocInt, Function.comp_def] using
    forall₂_congr fun w hw ↦ mulVec_mem_intVectors_iff (hg w hw)

/-- A bounded linear map `L` passes through the mean over the standard lattice that defines
`projOn S`. -/
lemma map_projOn_eq_integral (f : 𝒮 V) :
    L (V.projOn S f) =
      ∫ y : n → 𝔸f E in stdLattice E n, L (V.finHeisenbergOp (idem S.conjClosure • y) f)
        ∂latticeMeasure E n := by
  -- The orbit maps are continuous and the lattice is compact, so the strong integral converges.
  have h_int (u : 𝒮 V) :
      IntegrableOn (fun y ↦ V.finHeisenbergOp (idem S.conjClosure • y) u) (stdLattice E n)
        (latticeMeasure E n) :=
    isCompact_stdLattice.integrableOn _ (show Continuous fun y ↦
      semichar (idem S.conjClosure • y) • V.ϱ (finVec (idem S.conjClosure • y)) u by
        fun_prop [finVec, semichar])
  rw [L.integral_comp_comm (h_int f), projOn, strongIntegral_apply _ _ h_int]

/-- `projOn S f` is the mean of `finHeisenbergOp (idem S.conjClosure • y) f` over `y` in the
standard lattice. -/
lemma projOn_eq_integral (f : 𝒮 V) :
    V.projOn S f =
      ∫ y : n → 𝔸f E in stdLattice E n, V.finHeisenbergOp (idem S.conjClosure • y) f
        ∂latticeMeasure E n :=
  V.map_projOn_eq_integral 1 f

/-! ### The projection above a set of finite places -/

/-- If `L (finHeisenbergOp (idem S.conjClosure • y) f) = F y` for `y` in the standard lattice, then
`L (projOn S f)` is the mean of `F` over the lattice. -/
lemma map_projOn {f : 𝒮 V} {F : (n → 𝔸f E) → Y}
    (hF : ∀ y ∈ stdLattice E n, L (V.finHeisenbergOp (idem S.conjClosure • y) f) = F y) :
    L (V.projOn S f) = ∫ y : n → 𝔸f E in stdLattice E n, F y ∂latticeMeasure E n := by
  rw [map_projOn_eq_integral]
  exact setIntegral_congr_fun isOpen_stdLattice.measurableSet hF

/-- If `y` vanishes above `S ∪ S̄` in every coordinate, then `ϱ y` commutes with `projOn S`. -/
@[simp] lemma projOn_rho {y : n → 𝔸 E} (hy : ∀ i : n, ∀ w ∈ S.conjClosure, (y i).snd w = 0)
    (f : 𝒮 V) :
    V.projOn S (V.ϱ y f) = V.ϱ y (V.projOn S f) := by
  -- `V.ϱ y` commutes with the operators that `projOn S` averages, as `y` vanishes above
  -- `S.conjClosure`.
  have h_zero (i : n) : (y i).snd * idem S.conjClosure = 0 := by
    ext w
    by_cases hw : w ∈ S.conjClosure <;> simp [hy i w, hw]
  have h_comm (x : n → 𝔸f E) :
      V.ϱ y (V.finHeisenbergOp (idem S.conjClosure • x) f) =
        V.finHeisenbergOp (idem S.conjClosure • x) (V.ϱ y f) := by
    simp [adelicHeisenberg, rho_swap _ y, dotProduct, ← mul_rotate, h_zero, finHeisenbergOp,
      stdAddChar, stdForm, mulVec_diagonal, fst_sum, snd_sum, finVec]
  rw [projOn_eq_integral, V.map_projOn _ fun x _ ↦ h_comm x]

@[simp]
lemma projOn_integrated : V.projOn S (V.integrated v f) = V.integrated v (V.projOn S f) := by
  apply map_integrated
  intro y g
  simpa using V.projOn_rho (by simp [realVec]) g

/-! ### Real data and the vacuum -/

/-- Integrating against two real data in turn gives v ⊗ (w ⊗ f) = w(0)·(v ⊗ f). -/
@[simp]
lemma integrated_integrated : V.integrated v (V.integrated w f) = w 0 • V.integrated v f := by
  -- With the restriction `r` to the finite coordinates, `u ⊗ g` is the product of `u` and `r g`,
  -- and a product with first factor `w` restricts to `w 0` times its second factor.
  obtain ⟨r, hr_apply, hr_integrated⟩ := (adelicSum E s).exists_restriction
  have h_product (u : Model (realHeisenberg (realSigns E s))) (g : 𝒮 V) :
      V.integrated u g = (adelicSum E s).tmul u (r g) :=
    hr_integrated u g
  have h_restrict : r (V.integrated w f) = w 0 • r f := by
    ext b
    rw [h_product, hr_apply, tmul_apply, ContinuousAddEquiv.symm_apply_apply, IsVacuum.smul_apply]
  rw [h_product v, h_restrict, h_product v f]
  exact map_smul ((adelicSum E s).tmul v) (w 0) (r f)

/-- For g = (g_∞, g_f), ω(g)(v ⊗ f) = `New.Fock.realWeil`(g_∞)v ⊗ ω(g_f)f, where ⊗ is
`New.Space.integrated`, `New.Fock.realWeil` is the Weil representation on Fock space, and g_∞ is
read as a unitary matrix on the real coordinates. -/
lemma omega_integrated (g : G E s) (v : Model (realHeisenberg (realSigns E s))) (f : 𝒮 V) :
    V.ω g (V.integrated v f) = V.integrated (realWeil (blockU g.fst) v) (V.ω g.snd f) := by
  let tm (a : Model (realHeisenberg (realSigns E s))) (b : Model (finHeisenberg E n)) : 𝒮 V :=
    (adelicSum E s).tmul a b
  -- On a pure tensor `ω k` acts factor by factor, as the multiplier of `k` is a product.
  have h_tmul (k : G E s) a b :
      V.ω k (tm a b) = tm (realWeil (blockU k.fst) a) (weilRep finAction k.snd b) :=
    weilRep_tmul _ adelicAction (realAction _) finAction
      -- The multiplier of `k` is the multiplier of `blockU k.fst` times that of `k.snd`.
      (show weilMultiplier k = realMultiplier (blockU k.fst) * finMultiplier k.snd by
        rw [realMultiplier_blockU, weilMultiplier])
      (adeleMatrix_mulVec_adelicSum k) a b
  have h_pure a b :
      V.ω g (V.integrated v (tm a b)) =
        V.integrated (realWeil (blockU g.fst) v) (V.ω g.snd (tm a b)) := by
    have h_integrated_tm u a b : V.integrated u (tm a b) = a 0 • tm u b :=
      V.integrated_integrated u a _
    simp [h_integrated_tm, h_tmul]
  -- Both sides are bounded in `f`, so test on translates of the vacuum, which are pure tensors.
  suffices h_comp : V.ω g ∘L V.integrated v =
      V.integrated (realWeil (blockU g.fst) v) ∘L V.ω g.snd from DFunLike.congr_fun h_comp f
  refine V.ext_of_vacElem 1 fun y ↦ ?_
  have h_tensor : V.ω 1 (V.ϱ y V.vacElem) =
      tm (heisenbergOp ((adelicSum E s).equiv.symm y).fst IsVacuum.vacElem)
        (heisenbergOp ((adelicSum E s).equiv.symm y).snd IsVacuum.vacElem) := by
    rw [map_one, one_apply_eq_self, vacElem, ← (adelicSum E s).tmul_vacElem]
    -- `erw`: after unfolding `vacElem` the vector lies in `Model (adelicHeisenberg E s)`, which is
    -- `𝒮 V` only up to definitions.
    erw [heisenbergOp_tmul]
  rw [h_tensor]
  exact h_pure _ _

/-- The projection ⟨vac, f⟩ vac on the vacuum is the projection above all finite places followed
by the real vacuum projection. -/
lemma dataInner_vacElem_smul_vacElem :
    V.dataInner V.vacElem f • V.vacElem = V.projReal (V.projOn univ f) := by
  -- The left side is `f 0 • vacElem = ∫ vacElem y • ϱ y f`. As `vacElem` is the tensor product of
  -- the real and the finite vacuum, the integral splits, and its finite part is the mean
  -- `projOn univ`. (`erw`: `𝒮 V` and its vacuum are the model and the tensor-product vacuum only
  -- up to definitions.)
  erw [modelInner_vacElem, ← integrated_eq_smul, vacElem, ← (adelicSum E s).tmul_vacElem,
    integrated_tmul, map_projOn_eq_integral, map_integrated_eq_integral]
  -- By definition, the finite vacuum is `semichar` on the lattice and `0` off it.
  have h_finVac (y) : finVac y = (stdLattice E n : Set (n → 𝔸f E)).indicator semichar y := rfl
  simp [← integral_indicator, indicator_smul_left, ← heisenbergRep_right_rho, finHeisenbergOp,
    isOpen_stdLattice, IsOpen.measurableSet, h_finVac]
  -- What remains is the definition of `projReal`: integrating the real vacuum against the real
  -- Heisenberg operators; a rewrite lemma for it does not match the implicit arguments here.
  rfl

/-- `integrated v` commutes with the finite Heisenberg operators. -/
lemma integrated_finHeisenbergOp (y : n → 𝔸f E) (v : Model (realHeisenberg (realSigns E s)))
    (f : 𝒮 V) :
    V.integrated v (V.finHeisenbergOp y f) = V.finHeisenbergOp y (V.integrated v f) := by
  simp [rho_integrated, finVec.eq_unfold, finHeisenbergOp]

/-- Two finite Heisenberg operators commute up to the character value
`selfDualAddChar E (star y ⬝ᵥ x)`. -/
lemma finHeisenbergOp_comm (x y : n → 𝔸f E) (f : 𝒮 V) :
    V.finHeisenbergOp x (V.finHeisenbergOp y f) =
      selfDualAddChar E (Star.star y ⬝ᵥ x) • V.finHeisenbergOp y (V.finHeisenbergOp x f) := by
  -- The two scalars of `finHeisenbergOp_finHeisenbergOp` differ by this character value, as
  -- `traceOneAdele + star traceOneAdele = 1`.
  have h_arg : star traceOneAdele * star y ⬝ᵥ x =
      star y ⬝ᵥ x + -(traceOneAdele * star y ⬝ᵥ x) := by grind
  -- `-star_mul`: without it, instance search for `StarMul (𝔸f E)` loops under `← star_mul'`.
  simp [finHeisenbergOp_finHeisenbergOp, add_comm, star_dotProduct x, ← star_mul', -star_mul,
    selfDualAddChar_star, ← map_add_eq_mul, smul_smul, h_arg]

/-- The operators ϱ_f(x), x ∈ Ô^n, form a representation of the lattice Ô^n. -/
@[local simp] lemma finHeisenbergOp_add {x y : n → 𝔸f E} (hx : x ∈ stdLattice E n)
    (hy : y ∈ stdLattice E n) (f : 𝒮 V) :
    V.finHeisenbergOp (x + y) f = V.finHeisenbergOp x (V.finHeisenbergOp y f) := by
  -- The scalar of `finHeisenbergOp_finHeisenbergOp` is a value of `selfDualAddChar` at an integral
  -- adele, hence `1`.
  have h_scalar : selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) = 1 :=
    selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem)
      (star_dotProduct_mem hx hy))
  rw [finHeisenbergOp_finHeisenbergOp, h_scalar, one_smul]

/-- If `L (finHeisenbergOp (idem S.conjClosure • y) f)` is a constant `c` for `y` in the standard
lattice, then `L (projOn S f) = c`, as the standard lattice has measure `1` for
`latticeMeasure E n`. -/
lemma map_projOn_eq_const {f : 𝒮 V} {c : Y}
    (hc : ∀ y ∈ stdLattice E n, L (V.finHeisenbergOp (idem S.conjClosure • y) f) = c) :
    L (V.projOn S f) = c := by
  simp [V.map_projOn L hc, Measure.real]

/-- For `y` in the standard lattice, `finHeisenbergOp (idem S.conjClosure • y)` fixes
`projOn S f`. -/
lemma finHeisenbergOp_projOn {y : n → 𝔸f E} (hy : y ∈ stdLattice E n) (f : 𝒮 V) :
    V.finHeisenbergOp (idem S.conjClosure • y) (V.projOn S f) = V.projOn S f := by
  -- The mean over the lattice is invariant under translation by `y`.
  let F (x : n → 𝔸f E) : 𝒮 V := V.finHeisenbergOp (idem S.conjClosure • x) f
  have h_add (x) (hx : x ∈ stdLattice E n) :
      V.finHeisenbergOp (idem S.conjClosure • y) (F x) = F (y + x) := by
    simp only [F, smul_add, V.finHeisenbergOp_add (smul_mem_stdLattice (idem_mem_Ô _) hy)
      (smul_mem_stdLattice (idem_mem_Ô _) hx)]
  calc V.finHeisenbergOp (idem S.conjClosure • y) (V.projOn S f)
      = ∫ x in stdLattice E n, F (y + x) ∂latticeMeasure E n := V.map_projOn _ h_add
    _ = ∫ x in stdLattice E n, F x ∂latticeMeasure E n := setIntegral_add_left_eq_self_of_mem F hy
    _ = V.projOn S f := (V.projOn_eq_integral f).symm

/-- For a hermitian space `V : Space E n s` over the CM field `E` and a set `S` of finite places of
`E`, let `projOn S` be the operator on 𝒮(V) that averages the finite Heisenberg operator
`finHeisenbergOp` at the components above S ∪ S̄ of y, over y ∈ Ô^n. It is self-adjoint for the
sesquilinear form `dataInner` ⟨c, c′⟩ = ∫ c̄ c′ over 𝔸^n, that is ⟨P^S f, f′⟩ = ⟨f, P^S f′⟩. -/
lemma dataInner_projOn : V.dataInner (V.projOn S f) f' = V.dataInner f (V.projOn S f') := by
  -- Projecting the second argument does not change the pairing with `projOn S u`, since
  -- `projOn S u` is fixed by the unitary operators that `projOn S` averages.
  have h_inner (u u' : 𝒮 V) :
      V.dataInner (V.projOn S u) (V.projOn S u') = V.dataInner (V.projOn S u) u' := by
    refine V.map_projOn_eq_const _ fun (y : n → 𝔸f E) (hy : y ∈ stdLattice E n) ↦ ?_
    rw [← V.dataInner_finHeisenbergOp (idem S.conjClosure • y) _ u', V.finHeisenbergOp_projOn hy]
  have h_conj (u u' : 𝒮 V) : starRingEnd ℂ (V.dataInner u u') = V.dataInner u' u :=
    conj_modelInner u u'
  calc V.dataInner (V.projOn S f) f'
      = V.dataInner (V.projOn S f) (V.projOn S f') := (h_inner f f').symm
    _ = starRingEnd ℂ (V.dataInner (V.projOn S f') f) := by rw [← h_inner f' f, h_conj]
    _ = V.dataInner f (V.projOn S f') := h_conj _ _

/-- The value of f at an adelic vector y is the pairing of the translate ϱ(y) vac with f. -/
lemma val_eq_dataInner_rho_vacElem (f : 𝒮 V) (y : n → 𝔸 E) :
    f.val y = V.dataInner (V.ϱ y V.vacElem) f :=
  (modelInner_heisenbergOp_vacElem (x := y) (v := f)).symm

open scoped _root_.Classical in
/-- The coefficient ⟨ϱ_f(y) vac, vac⟩ of the vacuum is the indicator of the standard lattice Ô^n
at y. -/
lemma dataInner_finHeisenbergOp_vacElem_vacElem (y : n → 𝔸f E) :
    V.dataInner (V.finHeisenbergOp y V.vacElem) V.vacElem =
      if y ∈ stdLattice E n then 1 else 0 := by
  -- Up to the factor `semichar y` the coefficient is the value of the vacuum at `finVec y`, which
  -- is `semichar y` on the lattice and `0` off it.
  have h_vec : finVec y = (adelicSum E s).equiv (0, y) :=
    funext fun i ↦ Prod.ext (mul_zero _).symm rfl
  have h_value : V.dataInner (V.ϱ (finVec y) V.vacElem) V.vacElem = finVac y :=
    calc V.dataInner (V.ϱ (finVec y) V.vacElem) V.vacElem
        = vacuumFn (finVec y) := (V.val_eq_dataInner_rho_vacElem V.vacElem (finVec y)).symm
      _ = realVac 0 * finVac y := by rw [h_vec, (adelicSum E s).vac_equiv]
      _ = finVac y := by simp [realVac]
  have h_unit : starRingEnd ℂ (semichar y) * semichar y = 1 := by
    simp [semichar, selfDualAddChar_apply, ← coe_inv_eq_conj]
  split_ifs with hy <;>
    simp [finHeisenbergOp, map_smulₛₗ, h_value, finVac_of_mem, finVac_of_notMem, hy, h_unit]

/-- The vacuum is fixed by `finHeisenbergOp y` for every `y` in the standard lattice `Ô^n`. -/
@[simp] lemma finHeisenbergOp_vacElem {V : Space E n s} {y : n → 𝔸f E} (hy : y ∈ stdLattice E n) :
    V.finHeisenbergOp y V.vacElem = V.vacElem := by
  -- The unit vectors `u = ϱ_f(y) vac` and `vac` have inner product `1`, so they are equal.
  set u : 𝒮 V := V.finHeisenbergOp y V.vacElem with hu
  have h_left : V.dataInner u V.vacElem = 1 := by
    rw [hu, V.dataInner_finHeisenbergOp_vacElem_vacElem, ite_eq_left hy]
  have h_conj : starRingEnd ℂ (V.dataInner u V.vacElem) = V.dataInner V.vacElem u :=
    conj_modelInner u V.vacElem
  have h_right : V.dataInner V.vacElem u = 1 := by rw [← h_conj, h_left, map_one]
  have h_self : V.dataInner u u = 1 := by simp [hu, dataInner_finHeisenbergOp]
  refine sub_eq_zero.mp (V.eq_zero_of_dataInner_self ?_)
  simp [h_left, h_right, h_self]

@[simp]
lemma projOn_vacElem : V.projOn S V.vacElem = V.vacElem :=
  V.map_projOn_eq_const 1 fun _ hy ↦
    finHeisenbergOp_vacElem (smul_mem_stdLattice (idem_mem_Ô S.conjClosure) hy)

@[simp]
lemma projReal_vacElem : V.projReal V.vacElem = V.vacElem := by
  simpa using (V.dataInner_vacElem_smul_vacElem V.vacElem).symm

/-! ### Values of the projection, and the Weil operators on its image -/

omit [DecidableEq n] in
/-- The indicator of the vectors y that are integral at every place of T is the integral of the
character x ↦ ψ₀(y_T* x) over the standard lattice, where y_T = `idem T • y` is the part of y
above T. -/
lemma boxIndicator_eq_integral_selfDualAddChar (T : Set (FinPlace E)) (y : n → 𝔸f E) :
    boxIndicator n T y = ∫ x : n → 𝔸f E in stdLattice E n,
      selfDualAddChar E (star (idem T • y) ⬝ᵥ x) ∂latticeMeasure E n := by
  rw [integral_selfDualAddChar_stdLattice, boxIndicator]
  -- `y ∈ integralBox n T` is `idem T • y ∈ stdLattice E n` by definition.
  rfl

/-- Let P^S = `New.Space.projOn` S be the projection on vacua above the finite places S ∪ S̄, and
let ϱ_f(y) = `New.Space.finHeisenbergOp` y. If P^S f = f, then P^S ϱ_f(y)f is ϱ_f(y)f when y is
integral at every place of S ∪ S̄ (`New.boxIndicator` is its indicator), and 0 otherwise. -/
lemma projOn_finHeisenbergOp {f : 𝒮 V} (hf_fix : V.projOn S f = f) (y : n → 𝔸f E) :
    V.projOn S (V.finHeisenbergOp y f) =
      boxIndicator n S.conjClosure y • V.finHeisenbergOp y f := by
  -- Moving `finHeisenbergOp y` past the operators that `projOn S` averages leaves the mean of a
  -- character of the lattice, which is `1` or `0` (`integral_selfDualAddChar_stdLattice`).
  rw [boxIndicator_eq_integral_selfDualAddChar, ← integral_smul_const, ← hf_fix]
  refine V.map_projOn 1 fun x hx ↦ ?_
  simp [finHeisenbergOp_comm, V.finHeisenbergOp_projOn hx]

/-- The translate ϱ(y) vac of the vacuum by an adelic vector y is w ⊗ ϱ_f(y') vac for a vector w of
the real Fock space, where y' = `finCoord y` is the finite coordinate of y. -/
lemma exists_rho_vacElem_eq_integrated (y : n → 𝔸 E) :
    ∃ w : Model (realHeisenberg (realSigns E s)),
      V.ϱ y V.vacElem = V.integrated w (V.finHeisenbergOp (finCoord y) V.vacElem) := by
  refine (V.exists_rho_integrated_eq y Fock.vacVector).imp fun w hw ↦ ?_
  -- The vector `integrated vacVector vacElem` is the vacuum.
  simpa using hw V.vacElem

/-- P^S = `projOn S` multiplies the value of f at an adelic vector y by the indicator of the
condition that the finite coordinate `finCoord y` of y is integral above S ∪ S̄. -/
lemma projOn_val (f : 𝒮 V) (y : n → 𝔸 E) :
    (V.projOn S f).val y = boxIndicator n S.conjClosure (finCoord y) * f.val y := by
  -- Write `f y` as the inner product of `ϱ y vacElem` with `f` and move `projOn S` to that vector,
  -- where `projOn_finHeisenbergOp` gives the indicator at the finite coordinate `finCoord y`.
  obtain ⟨w, hw⟩ := V.exists_rho_vacElem_eq_integrated y
  rw [val_eq_dataInner_rho_vacElem, V.val_eq_dataInner_rho_vacElem f, ← dataInner_projOn, hw]
  by_cases h_int : finCoord y ∈ integralBox n S.conjClosure <;>
    simp [projOn_finHeisenbergOp, h_int]

/-- The projection for S ∪ S′ is the projection for S after the projection for S′. -/
lemma projOn_union {S' : Set (FinPlace E)} (f : 𝒮 V) :
    V.projOn (S ∪ S') f = V.projOn S (V.projOn S' f) := by
  classical
  refine IsVacuum.ext ?_
  -- By `projOn_val` both sides are `f x` times indicators of integrality conditions above the
  -- places; the condition for `S ∪ S'` is the conjunction of those for `S` and for `S'`.
  -- (`grind` alone does not unfold `boxIndicator`, so `simp` first states them place by place.)
  simp [projOn_val, mem_integralBox, idem_mul_mem_Ô]
  grind

/-- P^S is the operator on 𝒮(V) given by the mean over y in Ô^n of the finite Heisenberg operators
ϱ_f at the part of y above S ∪ S̄. P^S is a projection: P^S(P^S f) = P^S f. -/
lemma projOn_projOn (f : 𝒮 V) : V.projOn S (V.projOn S f) = V.projOn S f := by
  rw [← projOn_union, union_self]

/-- For a set S of finite places, P^S = `projOn S` is the operator on 𝒮(V) that averages
ϱ_f(y) = `finHeisenbergOp y` over y in the lattice Ô^n, keeping only the components of y above S ∪
S̄. Let g be in `G E s`, and suppose that at every place w of S the component of its finite part
lies in GL_n(O_w) = `New.localIntGL`. Then the Weil operator ω(g) commutes with P^S. -/
lemma omega_projOn {g : G E s} (hg : ∀ w ∈ S, g.snd.atPlace w ∈ localIntGL n w) (f : 𝒮 V) :
    V.ω g (V.projOn S f) = V.projOn S (V.ω g f) := by
  -- `g` permutes the operators in the mean: on vectors above `S ∪ S̄` it acts as its component
  -- `k` there, which keeps the lattice and its measure.
  let k : Gf E n := componentOn n S g.snd
  let F (y : n → 𝔸f E) : 𝒮 V := V.finHeisenbergOp (idem S.conjClosure • y) (V.ω g f)
  have hk_int (w : FinPlace E) (_ : w ∈ (univ : Set (FinPlace E))) :
      k.atPlace w ∈ localIntGL n w := by
    rw [atPlace_componentOn]
    split_ifs with hw
    · -- A place of `S.conjClosure` lies in `S` or is conjugate to a place of `S`.
      exact hw.elim (hg w) fun hw_star ↦ atPlace_star_mem_iff.mp (hg (star w) hw_star)
    · exact one_mem _
  have h_lattice : (k : Matrix n n (𝔸f E)).mulVec ⁻¹' stdLattice E n = stdLattice E n := by
    ext y
    simpa [mem_integralBox, mem_stdLattice] using k.mulVec_mem_integralBox hk_int (x := y)
  have h_measure : MeasurePreserving (k : Matrix n n (𝔸f E)).mulVec (latticeMeasure E n)
      (latticeMeasure E n) := finAction.measurePreserving k
  have hk_val : (k : Matrix n n (𝔸f E)) =
      idem S.conjClosure • (g.snd : Matrix n n (𝔸f E)) + (1 - idem S.conjClosure) • 1 := rfl
  have h_move (y : n → 𝔸f E) : (g.snd : Matrix n n (𝔸f E)) *ᵥ idem S.conjClosure • y =
      idem S.conjClosure • (k : Matrix n n (𝔸f E)) *ᵥ y := by
    simp [hk_val, add_mulVec, smul_mulVec, smul_smul, mul_sub, mulVec_smul, idem_mul_self]
  calc V.ω g (V.projOn S f)
      = ∫ y in stdLattice E n, F ((k : Matrix n n (𝔸f E)) *ᵥ y) ∂latticeMeasure E n :=
        V.map_projOn _ fun y _ ↦ by rw [omega_finHeisenbergOp, h_move]
    _ = ∫ y in stdLattice E n, F y ∂latticeMeasure E n := by
        rw [← h_measure.setIntegral_preimage_emb (Homeomorph.smul k).measurableEmbedding F
          (stdLattice E n), h_lattice]
    _ = V.projOn S (V.ω g f) := (V.projOn_eq_integral (V.ω g f)).symm

/-- Let P^S = `projOn S` be the operator on 𝒮(V) that averages the finite Heisenberg operators
ϱ_f(y) = `finHeisenbergOp y` over y in Ô^n, keeping only the components of y above S ∪
S̄ = `S.conjClosure`. Let `L` be a bounded linear map from 𝒮(V) to a Banach space `Y`, and let `f`
be a vector with P^S f = f. If `L` kills every vector v_P ⊗ ϱ_f(y) e = `integrated (polyVector
(realSigns E s) P) (finHeisenbergOp y vacElem)`, then L f = 0; here `P` runs over all complex
polynomials, v_P is the polynomial vector of Fock space, ⊗ is the integrated action v ⊗ f = ∫ v(x)
ϱ(x) f dx, e = `vacElem` is the vacuum (Gaussian times twisted lattice indicator), and `y` runs over
the finite adelic vectors that vanish above S ∪ S̄. -/
lemma map_eq_zero_of_map_integrated_eq_zero {f : 𝒮 V} (hf_fix : V.projOn S f = f) {L : 𝒮 V →L[ℂ] Y}
    (hL : ∀ (P : MvPolynomial (NumberField.InfinitePlace E × n) ℂ) (y : n → 𝔸f E),
      (∀ i : n, ∀ w ∈ S.conjClosure, y i w = 0) →
      L (V.integrated (polyVector (realSigns E s) P) (V.finHeisenbergOp y V.vacElem)) = 0) :
    L f = 0 := by
  -- It suffices that `L ∘ projOn S` kills the translates `ϱ y vacElem` of the vacuum.
  suffices h_zero : L ∘L V.projOn S = 0 by simpa [hf_fix] using DFunLike.congr_fun h_zero f
  refine V.ext_of_vacElem 1 fun (y : n → 𝔸 E) ↦ ?_
  obtain ⟨w, hw⟩ := V.exists_rho_vacElem_eq_integrated y
  -- The Fock vectors `w` for which `L` vanishes form a closed set that contains the dense
  -- polynomial vectors.
  have h_dense (x : n → 𝔸f E) (hx : ∀ i : n, ∀ u ∈ S.conjClosure, x i u = 0) :
      L (V.integrated w (V.finHeisenbergOp x V.vacElem)) = 0 :=
    isClosed_property denseRange_polyVector (L ∘L V.integrated.flip _).isClosed_ker
      (fun P ↦ hL P x hx) w
  -- The projection kills the vector unless the part of `finCoord y` above `S.conjClosure` is
  -- integral. Then that part fixes `vacElem`, and removing it leaves a vector that is zero above
  -- `S.conjClosure`.
  suffices h_box : finCoord y ∈ integralBox n S.conjClosure →
      L (V.integrated w (V.finHeisenbergOp (finCoord y) V.vacElem)) = 0 by
    show L (V.projOn S (V.ω 1 (V.ϱ y V.vacElem))) = 0
    simpa [projOn_finHeisenbergOp, apply_ite, hw] using h_box
  intro hy
  have h_int : idem S.conjClosure • finCoord y ∈ stdLattice E n := hy
  have h_off :
      L (V.integrated w
        (V.finHeisenbergOp (finCoord y + -(idem S.conjClosure • finCoord y)) V.vacElem)) = 0 :=
    h_dense _ fun i u hu ↦ by simp [hu]
  rw [← finHeisenbergOp_vacElem (neg_mem h_int), finHeisenbergOp_finHeisenbergOp, map_smul,
    map_smul, h_off, smul_zero]

/-- Let S be a set of finite places and P^S = `New.Space.projOn` S, the averaging operator on 𝒮(V)
given by the mean over y ∈ Ô^n of the finite Heisenberg operator at the part of y above S ∪ S̄. If
g ∈ G_f is supported on S ∪ S̄ (its component is 1 at all other places) and P^S f = f, then P^S
ω(g)f = Δ_f(g⁻¹)⁻¹ f. Here Δ_f = `New.finMultiplier` is the `glMultiplier` of g viewed as an
invertible matrix. -/
@[local simp] lemma projOn_omega {g : Gf E n} {f : 𝒮 V} (hg : g ∈ supportedOn n S)
    (hf_fix : V.projOn S f = f) :
    V.projOn S (V.ω g f) = (finMultiplier g⁻¹)⁻¹ • f := by
  -- By `map_eq_zero_of_map_integrated_eq_zero` it is enough to take
  -- `f = integrated P (finHeisenbergOp y vacElem)` with `y` zero above `S.conjClosure`; `g` fixes
  -- such `y`.
  refine sub_eq_zero.mp
    (V.map_eq_zero_of_map_integrated_eq_zero (L := V.projOn S * V.ω g - (finMultiplier g⁻¹)⁻¹ • 1)
      hf_fix fun P y hy ↦ ?_)
  rw [_root_.sub_apply, mul_apply_eq_comp, _root_.smul_apply,
    one_apply_eq_self, sub_eq_zero]
  -- `g` is `1` off `S.conjClosure` and `y` is `0` above it.
  have hgy_eq : g *ᵥ y = y := by
    ext i w
    by_cases hw : w ∈ S.conjClosure <;>
      simp_all [Gf.atPlace, mulVec_eq_sum, ← evalAt_apply, GeneralLinearGroup.ext_iff,
        Matrix.one_apply]
  -- Split the projection on `vacElem` into the real part, the part above `S.conjClosure` and the
  -- rest.
  have h_proj : V.dataInner V.vacElem (V.ω g V.vacElem) • V.vacElem =
      V.projReal (V.projOn S (V.projOn S.conjClosureᶜ (V.ω g V.vacElem))) := by
    have h_univ : conjClosure univ = conjClosure (S ∪ S.conjClosureᶜ) := by grind
    rw [dataInner_vacElem_smul_vacElem, ← projOn_union, projOn, projOn, h_univ]
  -- `ω g vacElem` is already a vacuum at the real places and off `S.conjClosure`, so `projOn S`
  -- alone sends it to this multiple of `vacElem`. Apply `integrated P ∘ finHeisenbergOp y`, which
  -- commutes with `projOn S` and `ω g`, to both sides of `h_proj`.
  replace h_proj :=
    congrArg (fun u : 𝒮 V ↦ V.integrated (polyVector (realSigns E s) P) (V.finHeisenbergOp y u))
      h_proj
  simp_all [← omega_projOn, omega_integrated, ← integrated_finHeisenbergOp, weilMultiplier,
    realMultiplier, finMultiplier_inv]
  -- What remains: `projOn S` commutes with `finHeisenbergOp y`, as `y` is `0` above
  -- `S.conjClosure`, and the real vacuum takes the value `1` at `0`.
  show V.integrated (polyVector (realSigns E s) P)
        (V.projOn S (V.finHeisenbergOp y (V.ω (1, g) V.vacElem))) =
      realVac 0 • V.integrated (polyVector (realSigns E s) P)
        (V.finHeisenbergOp y (V.projOn S (V.ω (1, g) V.vacElem)))
  simp_all [finHeisenbergOp, realVac, finVec]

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

/-- The finite part 𝒮_f: the subspace of 𝒮(V) spanned by the translates of the vacuum under the
finite Heisenberg operators `New.Space.finHeisenbergOp`. -/
noncomputable def finitePart (V : Space E n s) : Submodule ℂ (𝒮 V) :=
  span ℂ (range fun z ↦ V.finHeisenbergOp z V.vacElem)

@[simp]
lemma vacElem_mem_finitePart : V.vacElem ∈ V.finitePart := subset_span ⟨0, by simp⟩

/-- For a hermitian space `V : Space E n s` over a CM field `E` with Weil data, the real vacuum
projection `V.projReal` (the operator f ↦ ∫ exp(−|y|²/2) ϱ(y)f dy over real vectors y in Fock
coordinates) fixes every vector `f` of the finite part `V.finitePart`. The finite part is the
subspace of 𝒮(V) spanned by the translates of the vacuum under the finite Heisenberg operators. -/
@[simp]
lemma projReal_eq_self_of_mem_finitePart (hf : f ∈ V.finitePart) : V.projReal f = f := by
  induction hf using span_induction with
  | mem _ h_gen =>
    obtain ⟨z, rfl⟩ := h_gen
    -- `projReal` commutes with ϱ_f(z) and fixes the vacuum.
    rw [integrated_finHeisenbergOp, projReal_vacElem]
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
  | smul c f₁ _ h₁ => rw [map_smul, h₁]

attribute [irreducible] finitePart

end FinitePart

end New.Space

namespace New

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.ProductsAndTransport
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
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

/-- The homomorphism sending a pair of elements of the adelic unitary groups of signs s₁, s₂ to
their block-diagonal matrix, reindexed into the unitary group of signs s. -/
def G.blockEmb {E : Type*} [Field E] [NumberField E] [IsCMField E] (hs : s ∘ e = s₁ ⊕ᵥ s₂) :
    G E s₁ × G E s₂ →* G E s :=
  (reindex e (by simp [← hs, comp_assoc])).toMonoidHom.comp sum

/-- For the definite spaces `stdSpace` (all signs `1`; `hs` records that `e` keeps these signs), the
block diagonal element `blockEmb hs g` of a pair `g` lies in the rational points `Γ` of
`stdSpace E n` exactly when `g.fst` and `g.snd` lie in those of `stdSpace E n₁` and
`stdSpace E n₂`. -/
@[simp]
lemma SiegelWeil.blockEmb_mem_Gamma_iff (hs : (1 : n → ℤˣ) ∘ e = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))
    {g : G E 1 × G E 1} :
    blockEmb (e := e) hs g ∈ (stdSpace E n).Γ ↔
      g.fst ∈ (stdSpace E n₁).Γ ∧ g.snd ∈ (stdSpace E n₂).Γ := by
  simp [Space.mem_Gamma_iff_range, blockEmb, reindex_equiv e]

/-- The block diagonal embedding `blockEmb hs` of `G E s₁ × G E s₂` into `G E s` is a closed
embedding. -/
@[fun_prop]
lemma G.isClosedEmbedding_blockEmb : Topology.IsClosedEmbedding (blockEmb (E := E) hs) := by
  -- Reindexing along `e` has the continuous left inverse `reindex e.symm hs`, so it is a closed
  -- embedding; so is the block sum.
  have h_signs : (s₁ ⊕ᵥ s₂) ∘ e.symm = s := by simp [← hs, comp_assoc]
  have h_reindex : Topology.IsClosedEmbedding (reindex (E := E) e.symm hs).symm :=
    (reindex e.symm hs).toEquiv.right_inv.isClosedEmbedding (continuous_reindex e.symm hs)
      (continuous_reindex e h_signs)
  have h_sum : Topology.IsClosedEmbedding (sum : G E s₁ × G E s₂ →* G E (s₁ ⊕ᵥ s₂)) := by
    fun_prop
  exact h_reindex.comp h_sum

variable [WeilData E]

include hs

/-! ### The product of data -/

namespace Space

/-- For a sign-compatible splitting of the coordinates, the bounded bilinear map 𝒮(V₁) × 𝒮(V₂) →
𝒮(V), c₁ ⊠ c₂ = ∬ c₁(y₁)c₂(y₂) ϱ(y₁,0)ϱ(0,y₂)vac dy₁dy₂, where ϱ(y)c(x) = β(y,x)c(x−y). It is the
product of the underlying functions, see `New.Space.boxProd_val`. -/
def boxProd : 𝒮 V₁ →L[ℂ] 𝒮 V₂ →L[ℂ] 𝒮 V :=
  tmul
    { -- Join two vectors into one on `n₁ ⊕ n₂`, then relabel the coordinates along `e`.
      equiv :=
        ContinuousAddEquiv.trans
          (ContinuousAddEquiv.symm
            (ContinuousAddEquiv.mk' Homeomorph.sumArrowHomeomorphProdArrow (by simp [funext_iff])))
          { toFun x := x ∘ e.symm
            invFun x := x ∘ e
            left_inv := by cat_disch
            right_inv := by cat_disch
            map_add' := by cat_disch }
      -- Both `β` and the vacuum are products over the coordinates.
      beta_equiv := by
        simp +singlePass [adelicHeisenberg_beta_eq_prod]
        simp_all [funext_iff, reindex_equiv e]
        -- What is left differs only by unfolding the joining of two vectors.
        exact fun _ _ _ _ ↦ rfl
      vac_equiv := by
        simp +singlePass [vacuumFn_eq_prod]
        simp_all [funext_iff, reindex_equiv e]
        -- As for `beta_equiv`.
        exact fun _ _ ↦ rfl }

/-- Let `e` split the coordinates of `V` into those of `V₁` and `V₂`, compatibly with the signs
(`hs`). The bilinear map `boxProd hs` : 𝒮(V₁) × 𝒮(V₂) → 𝒮(V) is the product of the underlying
functions. It sends the pair of vacua of `V₁` and `V₂` (each a Gaussian times a twisted lattice
indicator) to the vacuum `V.vacElem` of `V`. -/
@[simp]
lemma boxProd_vacElem : boxProd hs V₁.vacElem V₂.vacElem = V.vacElem := tmul_vacElem _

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

section CoordChange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Heisenberg _root_.Rep _root_.GRHReadable.New.Heisenberg.Rep _root_.GRHReadable.New.stdLattice _root_.Complex _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg.IsVacuum

variable (E : Type*) [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]

/-- For signs `s` on `n` and `s₁` on `n₁` and a ring endomorphism `σ` of ℂ, a change of adelic
coordinates φ = A × B keeping the adelic bicharacter β of the Heisenberg group up to σ, where the
real part A keeps the Gaussian and the finite part B keeps Ô^n and turns x*x into −x*x. -/
structure CoordChange (σ : ℂ →+* ℂ) (s₁ : n₁ → ℤˣ) (s : n → ℤˣ) where
  /-- The change of coordinates: a bicontinuous additive bijection of adelic vectors. -/
  φ : (n → 𝔸 E) ≃ₜ+ (n₁ → 𝔸 E)
  /-- The real part `A`, acting on complex coordinates indexed by (infinite place, coordinate). -/
  realEquiv : (NumberField.InfinitePlace E × n → ℂ) ≃ₜ+ (NumberField.InfinitePlace E × n₁ → ℂ)
  /-- The finite part `B`, acting on finite adelic vectors. -/
  finEquiv : (n → 𝔸f E) ≃ₜ+ (n₁ → 𝔸f E)
  /-- In the coordinates `adelicSum`, the map `φ` is the product `A × B`. -/
  apply_adelicSum (y : (NumberField.InfinitePlace E × n → ℂ) × (n → 𝔸f E)) :
      φ ((adelicSum E s).equiv y) = (adelicSum E s₁).equiv (realEquiv y.fst, finEquiv y.snd)
  /-- `A` carries the real bicharacter of signs `s` to `σ` of that of signs `s₁`. -/
  beta_realEquiv (x y : NumberField.InfinitePlace E × n → ℂ) :
      σ ((realHeisenberg (realSigns E s₁)).β (realEquiv x) (realEquiv y)) =
        (realHeisenberg (realSigns E s)).β x y
  /-- `A` keeps the Gaussian exp(−|x|²/2). -/
  vac_realEquiv (x : NumberField.InfinitePlace E × n → ℂ) : realVac (realEquiv x) = realVac x
  /-- `B` keeps the finite bicharacter, `selfDualAddChar E` of ½ y*x, up to `σ`. -/
  selfDualAddChar_finEquiv (x y : n → 𝔸f E) :
      σ (selfDualAddChar E (half * Star.star (finEquiv y) ⬝ᵥ finEquiv x)) =
        selfDualAddChar E (half * Star.star y ⬝ᵥ x)
  /-- `B` turns x*x into −x*x. -/
  dot_finEquiv (x : n → 𝔸f E) : Star.star (finEquiv x) ⬝ᵥ finEquiv x = -Star.star x ⬝ᵥ x
  /-- `B` maps the standard lattice Ô^n onto the standard lattice Ô^{n₁}. -/
  finEquiv_mem (x : n → 𝔸f E) : finEquiv x ∈ stdLattice E n₁ ↔ x ∈ stdLattice E n

end CoordChange

namespace CoordChange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Heisenberg _root_.Rep _root_.GRHReadable.New.Heisenberg.Rep _root_.GRHReadable.New.stdLattice _root_.Complex _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₁ : Type*} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ}
  {σ : ℂ →+* ℂ} [RingHomIsometric σ]
  (D : CoordChange E σ s₁ s) {V : Space E n s} {V₁ : Space E n₁ s₁}

omit [RingHomIsometric σ] in
/-- A change of coordinates φ with twist σ keeps the adelic bicharacter up to σ: σ(β₁(φx,
φy)) = β(x, y), where β₁ and β belong to the signs `s₁` and `s`. -/
lemma beta_phi :
    ∀ x y : n → 𝔸 E, σ ((adelicHeisenberg E s₁).β (D.φ x) (D.φ y)) =
      (adelicHeisenberg E s).β x y := by
  -- in the coordinates `adelicSum` both sides split into a real and a finite factor
  simp [reindex_equiv (adelicSum E s).equiv, OrthogonalSum.beta_equiv, stdLattice.finHeisenberg,
    apply_adelicSum, beta_realEquiv, selfDualAddChar_finEquiv]

omit [RingHomIsometric σ] in
/-- A change of coordinates keeps the vacuum function: e(φx) = e(x) for e = `New.vacuumFn`. -/
lemma vacuumFn_apply : ∀ x : n → 𝔸 E, vacuumFn (D.φ x) = vacuumFn x := by
  -- `D.finEquiv` keeps the lattice and changes the sign of `x*x`, so it conjugates the finite
  -- vacuum, which is real.
  have h_fin (x : n → 𝔸f E) : stdLattice.finVac (D.finEquiv x) = stdLattice.finVac x := by
    rw [← isVacuum_finVac.conj_apply x]
    aesop (add simp [stdLattice.finVac, dot_finEquiv, finEquiv_mem, inv_eq_conj,
      AddChar.map_neg_eq_inv])
  simp [reindex_equiv (adelicSum E s).equiv, OrthogonalSum.vac_equiv, apply_adelicSum,
    vac_realEquiv, h_fin]

/-! ### Transport of data -/

/-- For a change of coordinates φ with twist σ, the continuous σ-semilinear map from 𝒮(V₁) to
𝒮(V) sending the coefficient function c to σ∘c∘φ. -/
def map : 𝒮 V₁ →SL[σ] 𝒮 V := IsVacuum.transport D.beta_phi D.vacuumFn_apply

/-- For a change of adelic coordinates `D` from signs `s₁` to signs `s` (a map φ = A × B that keeps
the Heisenberg bicharacter β up to `σ`, where A keeps the Gaussian and B keeps Ô^n), the induced map
`D.map` from 𝒮(V₁) to 𝒮(V) sends the vacuum `V₁.vacElem` to the vacuum `V.vacElem`. Here `V` and
`V₁` are hermitian spaces with a point, and the vacuum is the Gaussian times the twisted lattice
indicator. -/
@[simp]
lemma map_vacElem : D.map V₁.vacElem = V.vacElem :=
  ext (map_integral_and_map_vacuum D.beta_phi D.vacuumFn_apply).2

end CoordChange

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.OscillatorPair
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harmonic matrix coefficients of the Weil representation and oscillator pairs on matrices

Let ω₀ = `New.Fock.realWeil` be the Weil representation of U(ε) on the Fock space. Let u be block
diagonal with respect to labels d, and let P, Q be harmonic: ∂_i∂_j kills them whenever d_i = d_j
and ε_i ≠ ε_j. Then the coefficient ⟨v_Q, ω₀(u) v_P⟩ is an inner product after a linear
substitution, divided by the determinant of the negative block of u. The dual pair U(ε) × U(ε′) acts
on the Fock space of R × C matrices, and the pulled-back, det-twisted Weil representations of the
two factors form an oscillator pair.

## Main definitions and results

* `New.Fock.complexLinearPart`: the matrix formed from the positive block of u and the conjugate of
  its negative block; it is invertible.
* `New.Fock.fockMatrixCoeff_eq_fockInner`: the coefficient is an inner product after a linear
  substitution (`New.linSubst`), divided by the determinant of the negative block of u.
* `New.Fock.detTwist`: the Weil representation `New.Fock.realWeil` pulled back along a homomorphism
  f and twisted by det^γ; `New.Fock.isUnitaryRep_detTwist`, `New.Fock.isDerivedAction_detTwist`,
  `New.Fock.fockInner_detTwist_pos` give unitarity with polynomial growth of the operator norm
  (`New.IsUnitaryRep`), the derivative (`New.IsDerivedAction`) and positivity at positive definite
  elements.
* `New.OscillatorRep`, `New.OscillatorPair`: these three properties as a structure, for U(ε) acting
  on the Fock space of an arbitrary dual-pair datum `T : New.FockDualPair ε ε' ι`, and for commuting
  actions of U(ε) and of U(ε′) (the latter via `T.swap`).
* `New.Fock.oscillatorPair_detTwist`: the twisted left and right actions on matrices form such a
  pair.

Notions from other files:
* `New.USign`: for a vector of signs ε, the unitary group U(ε) of the diagonal matrix diag(ε).
* `New.Fock.fockInner`: the bounded sesquilinear form (c, c′) ↦ ∫ c̄ c′ on the Fock space,
  conjugate-linear in the first variable.
* `New.Fock.polyVector`: the linear map P ↦ v_P from complex polynomials to the Fock space,
  v_P(x) = P(ζ(x))exp(−|x|²/2), where ζ(x)_i is x̄_i at positive and x_i at negative coordinates.
* `New.Fock.fockMatrixCoeff`: the coefficient ⟨v_Q, ω₀(u) v_P⟩, written `fockMatrixCoeff u Q P`.
* `New.Fock.weilDeriv`: the derivative of `New.Fock.realWeil` on polynomials, the linear map u ↦ Σ
  u_ab A_a B_b, where (A_a, B_a) is (X_a, ∂_a) if ε_a = 1 and (−∂_a, X_a) otherwise; A_a is
  `raiseOp ε a` and B_a is `lowerOp ε a`.

## Relation to the literature

Known result: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). Here the
space is the L¹ (Feichtinger) space of vacuum coefficients rather than the Hilbert Fock space, and
weighted moments replace Schwartz seminorms. This file treats unitarity, growth, the derivative and
the coefficients between harmonic polynomials. Source: M. G. Davidson, The harmonic representation
of U(p,q) and its connection with the generalized unit disk, Pacific J. Math. 129 (1987), §1 and
Prop. 2.2; G. B. Folland, Harmonic Analysis in Phase Space (1989), ch. 1, 4; H. Reiter, Metaplectic
Groups and Segal Algebras, LNM 1382 (1989).
-/

/-!
## Matrix coefficients between harmonic polynomial vectors

The identities `New.Fock.fockMatrixCoeff_raiseOp` and `New.Fock.fockMatrixCoeff_lowerOp`, which
move `raiseOp` and `lowerOp` from one polynomial of a coefficient to the other, are solved for a
factor X_j on the left (`New.Fock.fockMatrixCoeff_X_mul`). Induction by Euler's identity
(`New.Fock.harmonic_induction`) then reduces `New.Fock.fockMatrixCoeff_eq_fockInner` to the overlap
of the vacuum with its image.
-/

/-!
## Oscillator pairs on the Fock space of matrices

The dual pair U(ε) × U(ε′) acts on the Fock space `New.Fock.fockSpace` of R × C matrices, with sign
ε_r ε′_c at the entry (r, c).
-/

namespace New.Fock

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.Kronecker _root_.MatrixOrder _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.Algebra.TensorProduct _root_.NonUnitalStarAlgHom _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] (ε : R → ℤˣ)
  (ε' : C → ℤˣ)

/-! ### The twisted Weil representation -/

variable {ε : R → ℤˣ} {ε' : C → ℤˣ} (f : USign ε →* USign ε') (γ : ℤ)

/-- The Weil representation `realWeil` of U(ε′) on the Fock space, pulled back along a homomorphism
`f` from U(ε) to U(ε′) and twisted by `det ^ γ`: `g` acts by `det g ^ γ • realWeil (f g)`. -/
@[simps] noncomputable def detTwist : USign ε →* fockSpace ε' →L[ℂ] fockSpace ε' where
  toFun g := (g : Matrix R R ℂ).det ^ γ • realWeil (f g)
  map_one' := by simp
  map_mul' := by simp [mul_zpow, mul_comm, smul_smul]

/-! ### Oscillator pairs -/

/-! ### The left and right actions on matrices -/

end New.Fock
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.IsotropicSplitting
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The sign function on two copies of p that is +1 on the first copy and −1 on the second. -/
abbrev hyperbolicSigns : p ⊕ p → ℤˣ := 1 ⊕ᵥ -1

/-- Hyperbolic space of rank `2 p`: the Gram matrix has blocks `(0, 1; 1, 0)`, and the adelic frame
carries it to the standard form with signs `+1` on the first `p` and `−1` on the last `p`
coordinates. The frame is `(1/√2) (1, −1; 1, 1)` at every infinite place and `(1, −c; ϵ, c ϵ̄)` at
the finite places, with `c` the integral unit `New.Weil.normNegOne` (`c̄ c = −1`) and
`ϵ = stdLattice.traceOneAdele` (`ϵ + ϵ̄ = 1`). -/
@[simps J]
noncomputable def hyperbolicSpace : Space E (p ⊕ p) (hyperbolicSigns p) :=
  -- The identities at the finite places use `star c * c = -1` and `ϵ + star ϵ = 1`, for the chosen
  -- integral adeles `c` of norm `-1` and `ϵ` of trace `1`.
  let c := normNegOne.1.1
  let ϵ : 𝔸f E := stdLattice.traceOneAdele
  { J := fromBlocks 0 1 1 0
    x := mkAdelicGL
      (fun _ ↦
        { val := (√2 : ℂ)⁻¹ • fromBlocks 1 (-1) 1 1
          inv := (√2 : ℂ)⁻¹ • fromBlocks 1 1 (-1) 1
          val_inv := by
            simp [fromBlocks_multiply, ← ext_iff, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
              Matrix.one_apply]
            grind
          inv_val := by
            simp [fromBlocks_multiply, ← ext_iff, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
              Matrix.one_apply]
            grind },
        { val := fromBlocks 1 (-c • 1) (ϵ • 1) ((c * star ϵ) • 1)
          inv := fromBlocks (star ϵ • 1) 1 ((star c * ϵ) • 1) (-star c • 1)
          val_inv := by
            simp [fromBlocks_multiply, ← ext_iff, Matrix.one_apply, ← mul_assoc]
            grind [star_normNegOne_mul_self]
          inv_val := by
            simp [fromBlocks_multiply, ← ext_iff, Matrix.one_apply, ← mul_assoc]
            grind [star_normNegOne_mul_self] })
    gram_point := by
      refine gram_mkAdelicGL ?_ ?_
      · simp [signMatrix, fromBlocks_conjTranspose, fromBlocks_map, fromBlocks_multiply, ← ext_iff,
          ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, diagonal_apply, Matrix.one_apply]
        grind
      · simp [fromBlocks_conjTranspose, fromBlocks_map, fromBlocks_multiply, ← ext_iff,
          Matrix.one_apply, ← mul_assoc]
        grind [star_normNegOne_mul_self] }

variable {E p}

/-- An adelic matrix `M` is orthonormal at infinity and integral: `M_wᴴ M_w = 1` at every infinite
place `w`, where `M_w` is the complex matrix of the components of `M` at `w`, and every entry of
`M` has its finite part in `Ô E`. -/
@[local simp]
def Exchange.IsOrthoIntegral {E : Type _} [Field E] [NumberField E] (M : Matrix m n (𝔸 E)) : Prop :=
  (∀ w : InfinitePlace E, (M.map (evalInf w))ᴴ * M.map (evalInf w) = 1) ∧
  ∀ (i : m) (k : n), (M i k).2 ∈ Ô E

end New

/-! ## Splitting along isotropic subspaces: Levi and unipotent parts -/

/-! ## Two opposite parabolic subgroups generate the group of a split space -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.NamedData
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The linear map sending finitely supported coefficients c_y to the operator ∑ c_y ϱ(αy₊) P^S
on 𝒮(V), y₊ the part of y above S ∪ S̄. -/
def heisenbergCombination (S : Set (FinPlace E)) : ((n → 𝔸f E) →₀ ℂ) →ₗ[ℂ] 𝒮 V →L[ℂ] 𝒮 V :=
  Finsupp.lift (𝒮 V →L[ℂ] 𝒮 V) ℂ (n → 𝔸f E) fun y ↦
    V.ϱ (finVec (idem S.conjClosure • y)) ∘L V.projOn S

/-- The linear map Ψ ↦ Ψ⊗ from functions on finite adelic vectors to operators on 𝒮(V):
`New.Space.heisenbergCombination` of chosen coefficients c, with `New.schrodingerCombination` c = Ψ
when such exist. -/
def schrodingerOp (S : Set (FinPlace E)) : ((n → 𝔸f E) → ℂ) →ₗ[ℂ] 𝒮 V →L[ℂ] 𝒮 V :=
  V.heisenbergCombination S ∘ₗ (exists_generalized_inverse (schrodingerCombination S)).choose

omit [DecidableEq n] in
/-- Over the vectors x integral off S, the integral of F x = 1(x+m) χ(z*(x+m)_S) c 1(z), with 1 the
indicator of integrality on S and χ = `New.stdLattice.selfDualAddChar`, is c if z is integral on S ∪
S̄ and 0 otherwise. The integrand `F` is given by the equation `h`. -/
lemma fourier_boxIndicator {F : (n → 𝔸f E) → ℂ} (m z : n → 𝔸f E) (c : ℂ)
    (h : ∀ x : n → 𝔸f E,
      boxIndicator n S (x + m) * selfDualAddChar E (star z ⬝ᵥ idem S • (x + m)) * c *
        boxIndicator n S z = F x) :
    ∫ x : n → 𝔸f E in integralBox n Sᶜ, F x ∂latticeMeasure E n =
      boxIndicator n S.conjClosure z * c := by
  classical
  -- The two boxes meet in the lattice, over which a character integrates to `1` or `0`.
  have h_lat :
      ∫ x in integralBox n Sᶜ, boxIndicator n S x *
          selfDualAddChar E (star z ⬝ᵥ idem S • x) ∂latticeMeasure E n =
        if star (idem S) • z ∈ stdLattice E n then 1 else 0 := by
    simpa [← integralBox_compl_inter (S := S),
      ← setIntegral_indicator isOpen_integralBox.measurableSet, Set.indicator] using
      integral_selfDualAddChar_stdLattice (star (idem S) • z)
  -- Shifting `x` by the part of `-m` at `S` removes `m` from the integrand.
  have h_shift_mem : idem S • -m ∈ integralBox n Sᶜ := by
    simp +contextual [mem_integralBox, idem_mul_mem_Ô]
  rw [← setIntegral_add_left_eq_self_of_mem (m := idem S • -m) _ h_shift_mem, ← funext h]
  simp_all [↓integral_mul_const, mem_integralBox, idem_mul_mem_Ô, star_idem, mem_stdLattice,
    smul_smul, idem_mul_self]
  -- `z` is integral on `S.conjClosure` when it is integral on `S` and on its conjugate.
  grind

/-! ### Naming is well defined when `S` is disjoint from its conjugate -/

attribute [irreducible] schrodingerOp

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


