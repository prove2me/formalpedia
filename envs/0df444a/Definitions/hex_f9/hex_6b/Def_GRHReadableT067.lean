-- Prove2me | Definitions.hex_f9.hex_6b.Def_GRHReadableT067
-- name    : GRHReadableT067
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:23:49.021641+00:00
-- url     : https://prove2.me/theorems/f96b967b-a14f-58ec-b5b6-518b4e20fb16
-- title:
--   Definitions bundle GRHReadableT067 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 122 declarations of that development: 26 definitions, 3 inductive types or structures, 1 instance and 92 theorems. The definitions and types are `GRHReadable.New.DiscreteModule.HasFewCocycles`, `GRHReadable.New.DiscreteModule.trivialisedCocycles`, `GRHReadable.New.DiscreteModule.trivialisedCocycles.map`, `GRHReadable.New.Filling.IsStable`, `GRHReadable.New.Filling.boxedPoints`, `GRHReadable.New.Filling.frameBoxRadius`, `GRHReadable.New.Filling.termsOver`, `GRHReadable.New.Floors.IntegralPlace.topEichler`, `GRHReadable.New.Floors.IntegralPlace.topEichlerMatrix`, `GRHReadable.New.Floors.PlaceData.floorIndexEnum`, `GRHReadable.New.Floors.PlaceData.groupMeasure`, `GRHReadable.New.Floors.PlaceData.partialGroupMeasure`, `GRHReadable.New.Floors.PlaceData.upperGram`, `GRHReadable.New.GalRep`, `GRHReadable.New.GaloisRep.HasJumpsAt`, `GRHReadable.New.GaloisRep.IsFiniteTypeAt`, `GRHReadable.New.GaloisRep.IsGoodAt`, `GRHReadable.New.GaloisRep.IsSphericalAbove`, `GRHReadable.New.GaloisRep.JumpsRelAt`, `GRHReadable.New.GaloisRep.PadicPlaceEmbedding`, `GRHReadable.New.GaloisRep.PolyKillsAt`, `GRHReadable.New.GaloisRep.decompRep`, `GRHReadable.New.SiegelWeil.IsNeighbourVector`, `GRHReadable.New.SiegelWeil.IsNeighbourVector.line`, `GRHReadable.New.SiegelWeil.MapsNeighbour`, `GRHReadable.New.SiegelWeil.neighbourResidues`, `GRHReadable.New.SiegelWeil.polarResidue`, `GRHReadable.New.link`, `GRHReadable.New.localCongruence`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity`, `Lib.ClassField.HeckeL.ContinuationAtOne`, `Lib.DiscreteSeries.Bessel.FrameFibre`, `Lib.DiscreteSeries.Bessel.SchurBound`, `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure`, `Lib.DiscreteSeries.Bruhat.FloorFibre`, `Lib.DiscreteSeries.Bruhat.FloorMeasures`, `Lib.DiscreteSeries.Bruhat.SphereFibres`, `Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`, `Lib.GaloisRep.Main.LocalConditions`, `Lib.PadicHodge.Crystalline.HodgeTateForms`, `Lib.PadicHodge.Crystalline.HodgeTateJumps`, `Lib.PadicHodge.Crystalline.Regularity`, `Lib.SiegelWeil.NeighbourLattices`, `Lib.SiegelWeil.OneVector.FinitePlaceDensity`, `Lib.Weil.MixedModel.NamedData`, `Lib.Weil.TameGaussSum`, `Lib.Weil.Unramified.HeckeGL`, `New.Spanning.Bessel.Basic`, `New.Spanning.Bessel.Orthonormality`, `New.Spanning.Frames.Levels`, `New.Spanning.RemainingTerms.Box`, `New.Spanning.Unfolding.Setup`.
--
--   **Imports.** It imports the bundles `GRHReadableT044`, `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT047`, `GRHReadableT048`, `GRHReadableT050`, `GRHReadableT051`, `GRHReadableT052` and `GRHReadableT053` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT081`, `GRHReadableT082`, `GRHReadableT083`, `GRHReadableT084` and `GRHReadableT089`; the statement `GRHReadable.New.DiscreteModule.trivialisedCocycles.hasFewCocycles_of_isShortExact`; the proof of `GRHReadable.New.DiscreteModule.trivialisedCocycles.hasFewCocycles_of_isShortExact`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_f3.hex_db.Def_GRHReadableT044
import Definitions.hex_86.hex_4e.Def_GRHReadableT045
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046
import Definitions.hex_94.hex_34.Def_GRHReadableT047
import Definitions.hex_28.hex_83.Def_GRHReadableT048
import Definitions.hex_8d.hex_a4.Def_GRHReadableT050
import Definitions.hex_c4.hex_46.Def_GRHReadableT051
import Definitions.hex_02.hex_cb.Def_GRHReadableT052
import Definitions.hex_15.hex_35.Def_GRHReadableT053

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.ContinuationAtOne
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- Let `ψ ≠ 1` be the finite part of a Hecke character of type `n` (`IsHeckeOfType ψ n`) and `S` a
finite set of finite places. The partial `L`-function `eulerProd (heckeCoeff ψ S)` is continuous on
`s ≥ 1`, and for some natural number `m` the values of `ψ` at the primes of degree one outside `S`
have mean `-m` (`HasPrimeDensity`), with no zero of the `L`-function on `s ≥ 1` if `m = 0`. -/
lemma exists_hasPrimeDensity (h : IsHeckeOfType ψ n) (hS : S.Finite) (hψ_ne : ψ ≠ 1) :
    ContinuousOn (eulerProd (heckeCoeff ψ S)) (Set.Ici 1) ∧
      ∃ m : ℕ, (m = 0 → ∀ s : ℝ, 1 ≤ s → eulerProd (heckeCoeff ψ S) s ≠ 0) ∧
        HasPrimeDensity (heckeCoeff ψ S) (-m) :=
  ⟨h.continuousOn_eulerProd hS hψ_ne, h.exists_hasPrimeDensity_neg_natCast hS hψ_ne⟩

end IsHeckeOfType

end New

end HeckeContinuation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Trivialised cocycles and power residue relations at split primes

Let `G` act on a discrete module `V`. A trivialised cocycle is a pair `(f, z)` of a continuous map
`z : G → V` vanishing on `I` and a map `f : X → V` with `g • f x = f (g • x) + z g`; when `X` is
nonempty, `z` is then a cocycle. At split primes off `N`, the values of such cocycles on tame
generators `γ i` of inertia satisfy linear relations.

## Main definitions and results

* `New.DiscreteModule.trivialisedCocycles`: pairs `(f, z)` of a continuous `z : G → V` vanishing on
  `I` and `f : X → V` with `g • f x = f (g • x) + z g`; so `z` is the coboundary of `f x` on the
  stabiliser of `x`.
* `New.DiscreteModule.trivialisedCocycles.exists_mem_of_orbit_reps`,
  `New.DiscreteModule.trivialisedCocycles.corestrict_mem`: such pairs are built from data at one
  point per orbit, and by corestriction.
* `New.DiscreteModule.trivialisedCocycles.hasFewCocycles_of_isShortExact`: the bound `(#V) ^ k` for
  the number of such pairs (`New.DiscreteModule.HasFewCocycles`) passes from the ends of a short
  exact sequence to the middle term.
* `New.IsLargeLevel.SplitPlaces.exists_powerResidueSymbols` (as one conjunction,
  `power_residue_reciprocity`): the `m`-th power residue symbols of the `N`-units of the field of
  `U` give linear relations among these values when `V` is trivial on `U`. If the field of `U` is
  totally complex, solutions of the relations give such cocycles.

Notions from other files:
* `New.DiscreteModule R G`: an `R`-module `V` with the discrete topology and a continuous `R`-linear
  action `ρ` of `G`; `New.DiscreteModule.restrictTo` restricts the action to a subgroup.
* `New.Z1`: the `R`-module of continuous 1-cocycles of `ρ`, that is, of continuous maps
  `f : G → M` with `f (g * h) = f g + ρ g (f h)`.
* `New.IsLargeLevel.SplitPlaces`: Split places for `U`. The subgroup `U` fixes the `m`-th roots of
  unity, and `m` divides `N`.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U; `fixedSUnitsRep` is the
  action of G / U on them.
* `New.IsTameGeneratorFor`: γ lies in the inertia group of A, and γy/y is the root of unity
  `New.rootPowHom Ω m 1` for some m-th root y of some uniformiser π of K for A.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

/-! ## Cocycles trivialised at places and corestriction -/

section TrivialisedCocycles

open _root_.GRHReadable.Function _root_.Function _root_.QuotientGroup _root_.MulAction _root_.Quotient _root_.QuotientGroup.Quotient _root_.MulAction.Quotient _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.GRHReadable.AddSubgroup _root_.AddSubgroup

namespace New.DiscreteModule

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (X : Type) [MulAction G X]
  (I : Set G) (V : DiscreteModule R G) {A B C : DiscreteModule R G} {ι : A.Hom B} {π : B.Hom C}

/-- Trivialised cocycles: pairs of f : X → V and continuous z : G → V vanishing on I, with
g f(x) = f(gx) + z(g) for all g, x. -/
def trivialisedCocycles : AddSubgroup ((X → V) × (G → V)) :=
  AddSubgroup.ofSub
    {p : (X → V.V) × (G → V.V) | Continuous p.2 ∧
      (∀ (g : G) (x : X), V.ρ g (p.1 x) = p.1 (g • x) + p.2 g) ∧ ∀ g ∈ I, p.2 g = 0}
    ⟨0, continuous_zero, by simp, by simp⟩ <| by
    rintro p ⟨hp, hp_triv, hp_zero⟩ q ⟨hq, hq_triv, hq_zero⟩
    refine ⟨hp.add hq.neg, fun g x ↦ ?_, fun g hg ↦ by simp [hp_zero g hg, hq_zero g hg]⟩
    simp [hp_triv, hq_triv]
    abel

/-- There are finitely many trivialised cocycles, at least one and at most `#V ^ k`. -/
abbrev HasFewCocycles (k : ℕ) : Prop :=
  Nat.card (V.trivialisedCocycles X I) ∈ Ioc 0 (Nat.card V ^ k)

namespace trivialisedCocycles

/-- For an equivariant map u : A → B, the additive map between the groups
`New.DiscreteModule.trivialisedCocycles` of A and B that composes both components of a pair of
functions with u. -/
def map (u : A.Hom B) : A.trivialisedCocycles X I →+ B.trivialisedCocycles X I :=
  AddMonoidHom.mk'
    (fun p ↦ ⟨p.1.map (Function.comp u) (Function.comp u), by
      obtain ⟨⟨f, z⟩, h_cont, h_triv, h_zero⟩ := p
      refine ⟨by fun_prop, fun g x ↦ ?_, fun g hg ↦ ?_⟩
      · simpa [u.isIntertwining] using congrArg u (h_triv g x)
      · simpa using congrArg u (h_zero g hg)⟩)
    (by simp)

variable {X I V} {k : ℕ}

omit [TopologicalSpace G] in
/-- With `x.out` the chosen representative of a coset `x ∈ G / H`, the element
`x.out⁻¹ * g * (g⁻¹ • x).out` lies in `H`. -/
lemma out_inv_mul_mul_out_mem (H : Subgroup G) (g : G) (x : G ⧸ H) :
    x.out⁻¹ * g * (g⁻¹ • x).out ∈ H := by
  have h_coset : (QuotientGroup.mk (g⁻¹ * x.out) : G ⧸ H) = QuotientGroup.mk (g⁻¹ • x).out := by
    rw [QuotientGroup.out_eq', ← smul_eq_mul, Quotient.mk_smul_out]
  simpa only [mul_inv_rev, inv_inv] using QuotientGroup.eq.mp h_coset

end trivialisedCocycles

end New.DiscreteModule

end TrivialisedCocycles

/-!
## Power residue relations among values on inertia at split primes

Fix primes `s.v i` off `N` with places `s.valuationSubring i` of `Ω`, Frobenii `s.φ i` in the open
normal subgroup `U` of `G = Gal(Ω/K)`, and tame generators `γ i` of inertia at
`s.valuationSubring i`. We describe the values `z (γ i)` of cocycles `z` that are trivialised above
`N` and infinity and vanish on the inertia `I` at all other primes off `N`.

`New.DiscreteUnits Ω` is `Ωˣ` written additively (as the discrete module `unitsModule G`;
`(unitsModule G).H0` is its `G`-invariants, and `ofBase` maps the units of the fixed field onto
them), so `m • r = y` means `r ^ m = y`, `unitsRep g r - r` is `g r / r`, and `New.rootPowHom Ω m a`
is `ζ ^ a` for a fixed primitive `m`-th root of unity `ζ`, and `cyclotomicCharMod Ω m g` is the
`c : ZMod m` with `g ζ = ζ ^ c`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorMeasures
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- Induction along the groups N_(<j), for a hermitian invertible Gram matrix. Suppose C 0 1 holds,
and C j ν implies C (j+1) (γν) for all γ in N_j. Then C j s holds for every s in N_(<j). -/
lemma unipotentBelow_induction {C : ℕ → T.G → Prop} (h_one : C 0 1)
    (h_step : ∀ j : ℕ, ∀ γ ∈ floorUnipotent j, ∀ ν : T.G, C j ν → C (j + 1) (γ * ν)) (j : ℕ) :
    ∀ s ∈ unipotentBelow j, C j s := by
  induction j with
  | zero =>
    intro s hs
    have h_eq : s = 1 :=
      eq_one_of_mem_floorGroup_inf ⟨floorGroup_zero.ge (mem_top s), hs⟩ (Or.inl le_rfl)
    rwa [h_eq]
  | succ j ih =>
    intro s hs
    -- write `s = γ * ν` with `γ ∈ floorGroup j` and `ν ∈ unipotentBelow j`; then `γ = s * ν⁻¹` lies
    -- in `unipotentBelow (j + 1)`
    obtain ⟨γ, hγ, ν, hν, rfl⟩ :=
      exists_floorGroup_mul_unipotentBelow (j := j) (unipotentBelow_le_partialUnitriangularGroup hs)
    have γ_mem : γ ∈ unipotentBelow (j + 1) :=
      (mul_mem_cancel_right (unipotentBelow_le_succ hν)).1 hs
    exact h_step j γ ⟨hγ, γ_mem⟩ ν (ih ν hν)

attribute [local simp ↓] _root_.GRHReadable.New.Floors.FloorGroups.heisenbergElem_mulVec
/-- Let `A` have a trace-one element τ and let `T.splitGram` be hermitian and invertible. For a < ϱ,
every g in N_a = G_a ∩ N_(<a+1) equals a Heisenberg element ν(v, β) of floor a, for some vector v on
the indices of floor at least a + 1 and some skew-adjoint β. Here ν(v, β) is the Eichler
transformation e*_a ↦ e*_a + v + (β − τh(v,v))e_a.

A weaker form of the standard parametrization of the unipotent radical of an isotropic line's
stabiliser by Eichler–Siegel transformations. It gives existence only, for one floor, without
uniqueness of parameters. -/
lemma exists_eq_heisenbergElem_of_mem (h : g ∈ floorUnipotent a) :
    ∃ p : ({ i // a + 1 ≤ floorOf i } → A) × skewAdjoint A, g = heisenbergElem a p := by
  obtain ⟨p, hp⟩ : ∃ p : ({ i // a + 1 ≤ floorOf i } → A) × skewAdjoint A,
      g⁻¹ * heisenbergElem a p ∈ floorGroup (a + 1) :=
    exists_heisenbergElem_mem_floorGroup ⟨unipotentBelow_le_partialUnitriangularGroup h.2, h.1⟩
  -- `g⁻¹ * heisenbergElem a p` lies in both `floorGroup (a + 1)` and `unipotentBelow (a + 1)`, so
  -- it is `1`
  have h_nilp : g⁻¹ * heisenbergElem a p ∈ unipotentBelow (a + 1) :=
    (mul_mem (inv_mem h) (heisenbergElem_mem_floorUnipotent a p)).2
  exact ⟨p, inv_mul_eq_one.1 (eq_one_of_mem_floorGroup_inf ⟨hp, h_nilp⟩ (by simp))⟩

/-- Let s be in G_{a+1}, so that s fixes the basis vectors of floor below a + 1. Let v be a vector
of the floors at least a + 1, extended by zero, let β be skew, and let ν(v,
β) = `heisenbergElem a (v, β)` be the Eichler transformation e*_a ↦ e*_a + v + (β − τh(v,v))e_a.
Then the sum of the entries just above the diagonal of the block of sν(v, β)s⁻¹ on the frame (f_0,
…, f_ϱ) = (e_0, …, e_(ϱ-1), z) equals −h(v, s⁻¹f_{a+1}), where s⁻¹f_{a+1} is
`orbitPoint a.succ s`. -/
lemma simpleRootSum_conj_heisenbergElem (hs : s ∈ floorGroup (a + 1)) :
    simpleRootSum (s * heisenbergElem a p * s⁻¹) =
      -(star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ orbitPoint a.succ s) := by
  -- conjugation by `s` applies `s` to the vector of the Heisenberg element
  rw [mul_heisenbergElem hs, mul_inv_cancel_right, ← form_mulVec_mulVec s,
    ← inclMatrix_mulVec_floor_block a.2 hs, orbitPoint_eq_iff.1 rfl]
  -- the entries at the simple roots are read off the matrix on the frame
  change ∑ b : Fin 𝔰.ϱ, frameMatrix (heisenbergElem (T := T) a _) b.castSucc b.succ = _
  simp [frameMatrix_heisenbergElem, vecMulVec_apply, Pi.single_apply, one_apply,
    (Fin.castSucc_lt_succ ..).ne]

end FloorGroups

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] (T : 𝔰.Form A) (m : ℕ)
  {n k Z : Type} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### The Haar measure of `V_l` -/

/-! ### Hyperbolic bases, Weyl elements and changes of coordinates -/

variable {ι T m} (F : HyperbolicBasis ι T m) (b : Fin 𝔰.n) [MeasurableSpace Z] {ζ : Measure Z}

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν]
  (σ : ℕ → Measure T.G) [∀ l, SFinite (σ l)]
  {i j : ℕ} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

/-- The measure `η_l = heisenbergMeasure l` on the unitary group `T.G` is invariant under right and
under left translation by every element `s` of `N_l = floorUnipotent l = G_l ∩ N_(<l+1)`, that is,
`η_l ∗ δ_s = η_l` and `δ_s ∗ η_l = η_l`. For `l < ϱ`, `η_l` is the image of Haar measure on
`V_(l+1)` times the skew measure under the Heisenberg parametrisation of `N_l`; otherwise it is the
unit mass at `1`. -/
lemma heisenbergMeasure_mconv_dirac [H : IsHermitianUnit T.splitGram] (h : s ∈ floorUnipotent l) :
    heisenbergMeasure l ∗ₘ dirac s = heisenbergMeasure l ∧
    dirac s ∗ₘ heisenbergMeasure l = heisenbergMeasure l := by
  fun_cases heisenbergMeasure
  case case2 hl =>
    simp [eq_one_of_mem_floorGroup_inf h (by grind)]
  case case1 hl =>
    obtain ⟨⟨v, t⟩, rfl⟩ := exists_eq_heisenbergElem_of_mem (a := ⟨l, hl⟩) h
    -- By `heisenbergElem_mul`, multiplication by `heisenbergElem a (v, t)` on either side
    -- translates the skew parameter, which `P.skewMeasure` absorbs, and translates the vector by
    -- `v`, which volume absorbs.
    have skew_inv (Φ : T.G → ℝ≥0∞) (w : {i : 𝔰.BesselIndex // l + 1 ≤ floorOf i} → A)
        (β₀ : skewAdjoint A) :
        ∫⁻ β, Φ (heisenbergElem ⟨l, hl⟩ (w, β + β₀)) ∂P.skewMeasure =
          ∫⁻ β, Φ (heisenbergElem ⟨l, hl⟩ (w, β)) ∂P.skewMeasure :=
      lintegral_add_right_eq_self (fun β ↦ Φ (heisenbergElem ⟨l, hl⟩ (w, β))) β₀
    have vec_inv (Φ : T.G → ℝ≥0∞) :
        ∫⁻ w, ∫⁻ β, Φ (heisenbergElem ⟨l, hl⟩ (w + v, β)) ∂P.skewMeasure =
          ∫⁻ w, ∫⁻ β, Φ (heisenbergElem ⟨l, hl⟩ (w, β)) ∂P.skewMeasure :=
      lintegral_add_right_eq_self (fun w ↦ ∫⁻ β, Φ (heisenbergElem ⟨l, hl⟩ (w, β)) ∂P.skewMeasure) v
    constructor
    all_goals
      refine ext_of_lintegral _ fun Φ hΦ ↦ ?_
      simp (disch := fun_prop) [heisenbergElem_mul, add_assoc, add_comm t, add_comm v, skew_inv,
        vec_inv, ↓ mconv_dirac, ↓ lintegral_map, ↓ lintegral_prod, ↓ dirac_mconv]

/-! ### Convolutions along the floors, quadric measures and Plancherel -/

variable {σ}

/-- Let `b ≤ ϱ` and let `Z` be a nonempty standard Borel space. Let `Φ : T.G → Z` be a measurable
function that is left invariant under `Q_(b+1) ∩ G_b`, where `Q_(b+1)` is the partially
unitriangular group `partialUnitriangularGroup (b + 1)` and `G_b = floorGroup b` is the group of
isometries fixing every basis vector of floor below `b`. Then there is a measurable `Ψ` on vectors
with `Φ σ = Ψ (orbitPoint b σ)` for every `σ ∈ G_b`, where `orbitPoint b σ = σ⁻¹ f_b` and `f_b` is
the vector of index `b` in the frame `(e_0, …, e_{ϱ-1}, z)`. -/
lemma exists_factor_orbitPoint [StandardBorelSpace Z] [Nonempty Z] {Φ : T.G → Z} (hΦ : Measurable Φ)
    (h_inv : (partialUnitriangularGroup (b + 1) ⊓ floorGroup b).FixesLeft Φ) :
    ∃ Ψ : (𝔰.BesselIndex → A) → Z, Measurable Ψ ∧ ∀ σ ∈ floorGroup b, Φ σ = Ψ (orbitPoint b σ) := by
  -- On `floorGroup b` the invariant function `Φ` factors through `orbitPoint b`, as
  -- `Ψ ∘ orbitPoint b`. The source is standard Borel and the range of `orbitPoint b` is countably
  -- separated, so `Ψ` is measurable on that range; it extends measurably to all vectors because `Z`
  -- is standard Borel and nonempty.
  have : StandardBorelSpace (T.floorGroup b) := measurableSet_floorGroup.standardBorel
  have h_factors : FactorsThrough (Φ ∘ (↑)) fun σ : T.floorGroup b ↦ orbitPoint b σ.1 :=
    fun σ τ h ↦ by simpa using h_inv _ (inv_mul_mem_of_orbitPoint_eq σ⁻¹.2 τ⁻¹.2 h) τ
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (𝔰.BesselIndex → A) → Z,
      Φ ∘ (↑) = Ψ ∘ fun σ : T.floorGroup b ↦ orbitPoint b σ.1 :=
    (factorsThrough_iff _).1 h_factors
  have h_meas : Measurable (Ψ ∘ fun σ : T.floorGroup b ↦ orbitPoint b σ.1) := by
    rw [← hΨ]
    exact hΦ.comp (by fun_prop)
  rw [Measurable.measurable_comp_iff_restrict (by fun_prop)] at h_meas
  obtain ⟨Ψ', hΨ'_meas, hΨ'⟩ := h_meas.exists_eq_measurable_comp
  refine ⟨Ψ', hΨ'_meas, fun σ hσ ↦ ?_⟩
  calc Φ σ = Ψ (orbitPoint b σ) := congrFun hΨ ⟨σ, hσ⟩
    _ = Ψ' (orbitPoint b σ) := congrFun hΨ' ⟨orbitPoint b σ, ⟨σ, hσ⟩, rfl⟩

/-- If every `σ l` is carried by `G_l`, then so is the descending convolution starting at `l`. -/
lemma ae_descConv_mem (h : ∀ {l : ℕ}, ∀ᵐ x : T.G ∂σ l, x ∈ floorGroup l) :
    ∀ᵐ x : T.G ∂descConv σ l i, x ∈ floorGroup l := by
  fun_induction descConv with
  | case1 => simp
  | case2 a i ih =>
    exact ae_mem_mconv (ih.mono (floorGroup_anti a.le_succ)) h measurableSet_floorGroup

variable [H : IsHermitianUnit T.splitGram]

/-- Let `η_i = heisenbergMeasure i` be the measure on the unitary group `T.G` carried by the
Heisenberg group `N_i`: the image of Haar measure on `V_(i+1)` times the skew measure of the place
for `i < ϱ`, and the unit mass at `1` otherwise. Let `η_{<j} = ascConv heisenbergMeasure j` be the
convolution `η₀ ∗ ⋯ ∗ η_{j−1}`, which is the Dirac mass at `1` if `j = 0`. For every `s` in
`G_j = T.floorGroup j`, the unitary elements fixing every basis vector of floor below `j`, the Dirac
mass at `s` commutes with `η_{<j}` under convolution. -/
lemma ascConv_heisenbergMeasure_dirac_comm :
    ∀ s ∈ T.floorGroup j,
      dirac s ∗ₘ ascConv heisenbergMeasure j = ascConv heisenbergMeasure j ∗ₘ dirac s := by
  induction j with
  | zero => simp [ascConv]
  | succ j ih =>
    intro s hs
    rw [ascConv, ← mconv_assoc, ih s (floorGroup_anti j.le_succ hs), mconv_assoc,
      dirac_mconv_heisenbergMeasure_comm hs, mconv_assoc]

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-! ### The dilation and conjugation invariance -/

/-! ### Lebesgue measure in the free entries is a two-sided Haar measure -/

open scoped _root_.Classical in
/-- The free entries of 𝖴 are those of 𝖴⁰ together with the entries above the diagonal
(`UpperEntries 𝔰.n`, with n = ϱ + 1) of the block on the frame e_0, …, e_{ϱ-1}, z. Regrouping
the coordinates accordingly preserves volume. -/
lemma exists_measurableEquiv_freeEntries_eq_prod :
    ∃ regroup : (Subtype (IsFreeEntry (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ) ≃ᵐ
        UpperEntries 𝔰.n × (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ),
      MeasurePreserving regroup ∧
      ∀ M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ, regroup (freeEntries IsFreeEntry M) =
        (fun y : {y : Fin 𝔰.n × Fin 𝔰.n // y.1 < y.2} ↦
          M (𝔰.besselFrame y.val.1) (𝔰.besselFrame y.val.2), freeEntries IsFreeEntry₀ M) := by
  -- As `y.1 < y.2`, row `y.1` of the frame is some e_a and not the last vector z.
  let frame (y : {y : Fin 𝔰.n × Fin 𝔰.n // y.1 < y.2}) : Fin 𝔰.ϱ × 𝔰.BesselIndex :=
    (y.val.1.castPred (Fin.ne_last_of_lt y.property), 𝔰.besselFrame y.val.2)
  have h_free : ∀ x : {y : Fin 𝔰.n × Fin 𝔰.n // y.1 < y.2} ⊕ Subtype IsFreeEntry₀,
      IsFreeEntry (Sum.elim frame Subtype.val x) := by
    -- The columns of the frame to the right of row a have level between a + 1 and ϱ.
    simp [frame, IsFreeEntry, forall_fin_succ']
    lia
  have h_bij : Bijective (Subtype.coind (Sum.elim frame Subtype.val) h_free) := by
    refine ⟨?_, ?_⟩
    · -- The columns of the frame are not free positions of 𝖴⁰.
      simp [frame, Injective, Subtype.coind, forall_fin_succ']
      lia
    · -- A free position of 𝖴 has its column in the frame or is free for 𝖴⁰.
      simp [frame, Surjective, Subtype.coind, exists_fin_succ']
      lia
  let idx := Equiv.ofBijective _ h_bij
  let splitEntries : (Subtype (IsFreeEntry (𝔰 := 𝔰)) → ℂ) ≃ᵐ
      UpperEntries 𝔰.n × (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) idx).symm.trans (.sumPiEquivProdPi _)
  have h_split : MeasurePreserving splitEntries :=
    (volume_measurePreserving_sumPiEquivProdPi _).comp
      (volume_measurePreserving_piCongrLeft _ idx).symm
  refine ⟨(splitEntries.prodCongr (.refl _)).trans .prodAssoc,
    volume_preserving_prodAssoc.comp (h_split.prod (.id _)), fun M ↦ ?_⟩
  refine Prod.ext (funext fun y ↦ ?_) rfl
  change M (.inl (frame y).1) (frame y).2 = M (𝔰.besselFrame y.val.1) (𝔰.besselFrame y.val.2)
  rw [← besselFrame_castSucc, castSucc_castPred]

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
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.FrameFibre
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Haar measure of G₁ and the fibre measure on frames

The group `New.Shape.G₁` is the unitary group of the form `New.Shape.J₁`, of rank `r`, with basis
`e_a`, `x_i`, `z`, `e*_a`: there are `ϱ` hyperbolic pairs `e_a, e*_a`, the span `X₀` of the `x_i` is
positive definite of rank `k`, and `z` is negative. The frame is `e_0, …, e_{ϱ-1}, z`, and 𝖴⁰ is the
unipotent group `New.Shape.Form.besselU0` that fixes it. The file compares Haar measure of G₁ with
the fibre measure of the Gram map on tuples of vectors.

Notions from other files:
* `New.LeGramFibre J E m` says that the image of `m` under `g ↦ g E` is at most the fibre measure of
  the Gram map `E' ↦ E'ᴴ J E'` over the Gram matrix of `E`.
* `New.LeFibreMeasure μ ν π b l` says that `l` is at most the fibre measure `dμ / dν` of `π` over
  `b`.
* `New.volU j` is `vol U(j)`; the measure `volume` on G₁ is Haar measure, normalised through the
  compact dual, and on the unitary group H = U(X₀) it is the Haar measure of mass one.

Main results:
* `New.LeGramFibre.mconv_embedH_le`: tuples with the Gram matrix of the basis vectors outside `X₀`.
  These vectors have fixer `H = U(X₀)`; if their image under `m` is below the fibre measure, then
  `m ∗ dh` is at most `vol U(r) / (2 ^ (r - k) vol U(k))` times Haar measure of G₁.
* `New.RealPlace.lintegral_eq_unipotent_coords`: Lebesgue measure on the `ϱ`-tuples dual to
  `e_0, …, e_{ϱ-1}` and orthogonal to `z`, in coordinates given by 𝖴⁰ and the Gram matrix.
* `New.LeGramFibre.mconv_fixerHaar_le`: frames. The standard frame has fixer 𝖴⁰ H, with the measure
  `ds = New.RealPlace.fixerHaar`; if the image of the frame under `m` is below the fibre measure,
  then `m ∗ ds` is at most `vol U(r) / (2 ^ (ϱ + 1) vol U(k))` times Haar measure of G₁.

## Relation to the literature

Known result: the fibre measure of the Gram map on tuples of vectors, in terms of Haar measure of
the unitary group. The file proves the inequality that is used. Siegel, Über die analytische Theorie
der quadratischen Formen, Ann. of Math. 36 (1935).
-/

noncomputable section

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.Fintype _root_.ENNReal _root_.Matrix.Norms.L2Operator

variable {𝔰 : Shape} {n : Type} [Fintype n] [DecidableEq n]

/-- The columns of `definiteCols`, the basis vectors `x_i` of `X₀`, are orthonormal for the standard
hermitian form. -/
theorem conjTranspose_definiteCols_mul_self : 𝔰.definiteColsᴴ * 𝔰.definiteCols = 1 :=
  inclMatrix_gram_eq_one (by simp)

/-- The matrix `J₁` of the form fixes the basis vectors `x_i` of `X₀`. -/
theorem J₁_mul_definiteCols : 𝔰.J₁ * 𝔰.definiteCols = 𝔰.definiteCols := by
  simp [J₁_eq, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc,
    conjTranspose_definiteCols_mul_self,
    inclMatrix_gram_eq_zero]

/-- For `h` in the unitary group `H` of `X₀`, the element `embedH h` of `G₁` acts on the basis
vectors `x_i` of `X₀` by the matrix `h`. -/
theorem embedH_mul_definiteCols (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    (embedH h).val.val * 𝔰.definiteCols = 𝔰.definiteCols * h.val.val := by
  simp [coe_embedH, actOnCols, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc,
    conjTranspose_definiteCols_mul_self]

/-- Let `f` be a measurable map to the unitary group `G₁` whose values all fix the tuple of
vectors given by the columns of `E`. Then almost every element for the image of `μ` under `f`
fixes this tuple. -/
theorem ae_map_mul_eq {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → 𝔰.G₁}
    {E : Matrix 𝔰.BesselIndex n ℂ} (hf : Measurable f) (h_fix : ∀ x : X, (f x).val.val * E = E) :
    ∀ᵐ g : 𝔰.G₁ ∂μ.map f, g.val.val * E = E :=
  (ae_map_iff hf.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)).2
    (.of_forall h_fix)

/-! ### Tuples whose complement is definite -/

/-- The definite case, with `k` the dimension of `X₀`. On `k`-tuples of vectors of `X₀`, the image
under `h ↦ h (x_i)` of `vol U(k) / 2 ^ k` times the Haar probability measure of `H = U(X₀)`,
embedded in `G₁` by `embedH`, is at most the fibre measure (`LeFibreMeasure`) of the Gram map
`gramCoords` over the Gram matrix of the `x_i`, the columns of `definiteCols`. Here `volU k` is
`vol U(k)`. -/
theorem leFibreMeasure_definiteCols :
    LeFibreMeasure (volume.map fun x : Matrix 𝔰.κ 𝔰.κ ℂ ↦ 𝔰.definiteCols * x) volume
      (gramCoords 𝔰.J₁) (gramCoords 𝔰.J₁ 𝔰.definiteCols)
      ((ENNReal.ofReal (volU 𝔰.k / 2 ^ 𝔰.k) • volume.map embedH).map
        fun g : 𝔰.G₁ ↦ g.val.val * 𝔰.definiteCols) := by
  -- Transport the statement for `U(k)` along `x ↦ definiteCols * x`, which preserves Gram matrices.
  let φ : Matrix 𝔰.κ 𝔰.κ ℂ → Matrix 𝔰.BesselIndex 𝔰.κ ℂ := fun x ↦ 𝔰.definiteCols * x
  have h_gram (x : Matrix 𝔰.κ 𝔰.κ ℂ) : gramCoords 𝔰.J₁ (φ x) = gramCoords 1 x := by
    rw [gramCoords, gram_mul, Matrix.mul_assoc _ 𝔰.J₁, J₁_mul_definiteCols,
      conjTranspose_definiteCols_mul_self,
      gramCoords]
  have h_haar : LeFibreMeasure volume volume (gramCoords 𝔰.J₁ ∘ φ) (gramCoords 𝔰.J₁ (φ 1))
      ((ENNReal.ofReal (volU 𝔰.k / 2 ^ 𝔰.k) • volume).map
        fun h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ↦ h.val.val * (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) := by
    simpa only [LeGramFibre, Function.comp_def, h_gram] using leGramFibre_haar (J := 1)
  simpa (disch := fun_prop) only [φ, ← Measure.map_smul, Measure.map_map, Function.comp_def,
    Matrix.mul_one, embedH_mul_definiteCols] using
    h_haar.map (φ := φ) (by fun_prop) (by fun_prop) (by fun_prop)

/-- The fibre measure on tuples with a definite complement. `G₁` is the unitary group of the
hermitian form with Gram matrix `J₁`: ϱ hyperbolic pairs, the identity on `X₀` (basis `x_i`,
`i ∈ κ`) and `h(z, z) = −1`. Let `e` enumerate the basis, indexed by `BesselIndex`, with the `x_i`
last (`indexX₀ i` is the index of `x_i`), and let `E` be the tuple of the other `r - k = 2 ϱ + 1`
basis vectors. Suppose the image of `m` under `g ↦ g E` is at most the fibre measure `dY / dT` of
the Gram map over the Gram matrix of `E` (`LeGramFibre`). Then the convolution of `m` with the Haar
probability measure of `H = U(X₀)`, embedded in `G₁` by `embedH`, is at most
`vol U(r) / (vol U(k) 2 ^ (2 ϱ + 1))` times Haar measure of `G₁`, normalised through its compact
dual. Here `inclMatrix ℂ f` has the basis vectors with indices `f j` as columns and `volU j` is
`vol U(j)`. -/
theorem _root_.GRHReadable.New.LeGramFibre.mconv_embedH_le (e : n ⊕ 𝔰.κ ≃ 𝔰.BesselIndex)
    (he : ∀ i : 𝔰.κ, e (Sum.inr i) = 𝔰.indexX₀ i) {m : Measure 𝔰.G₁} [SFinite m]
    (hm : LeGramFibre 𝔰.J₁ (inclMatrix ℂ (e ∘ Sum.inl)) m) :
    m ∗ₘ volume.map embedH ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k / 2 ^ (2 * 𝔰.ϱ + 1)) • volume := by
  -- Complete `g E` to a basis by `k` vectors orthogonal to it, which is the definite case, and
  -- compare with the fibre measure on bases.
  set E : Matrix 𝔰.BesselIndex n ℂ := inclMatrix ℂ (e ∘ Sum.inl)
  set c : ℝ := volU 𝔰.k / 2 ^ 𝔰.k
  have hc : 0 < c := div_pos (volU_pos _) (by positivity)
  have hE : Eᴴ * E = 1 := inclMatrix_gram_eq_one (e.injective.comp Sum.inl_injective)
  have hXE : 𝔰.definiteColsᴴ * E = 0 := inclMatrix_gram_eq_zero fun i j ↦ by simp [← he]
  have h_orth : Eᴴ * 𝔰.J₁ * 𝔰.definiteCols = 0 := by
    simpa [Matrix.mul_assoc, J₁_mul_definiteCols] using congrArg conjTranspose hXE
  have h_linear : LeFibreMeasure volume volume (fun y : Matrix 𝔰.BesselIndex 𝔰.κ ℂ ↦ Eᴴ * 𝔰.J₁ * y)
      (Eᴴ * 𝔰.J₁ * 𝔰.definiteCols) (volume.map fun x : Matrix 𝔰.κ 𝔰.κ ℂ ↦ 𝔰.definiteCols * x) := by
    simpa only [h_orth, Matrix.mul_zero, zero_add] using leFibreMeasure_conjTranspose_mul_mul hE
      conjTranspose_definiteCols_mul_self h_orth (by simp [← card_congr e]) (0 : Matrix n 𝔰.κ ℂ)
  have h_join : joinCols e (E, 𝔰.definiteCols) = 1 := by
    rw [← LinearEquiv.eq_symm_apply, Shape.definiteCols, ← funext he]
    rfl
  have h_embed (u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : (embedH u).val.val * E = E := by
    simp [coe_embedH, actOnCols, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, hXE]
  have h_definite : LeFibreMeasure volume (volume.prod volume)
      (fun y : Matrix 𝔰.BesselIndex 𝔰.κ ℂ ↦ (Eᴴ * 𝔰.J₁ * y, gramCoords 𝔰.J₁ y))
      (Eᴴ * 𝔰.J₁ * 𝔰.definiteCols, gramCoords 𝔰.J₁ 𝔰.definiteCols)
      ((ENNReal.ofReal c • volume.map embedH).map fun g : 𝔰.G₁ ↦ g.val.val * 𝔰.definiteCols) :=
    h_linear.trans leFibreMeasure_definiteCols (by fun_prop)
  have h_basis : LeGramFibre 𝔰.J₁ (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)
      (m ∗ₘ (ENNReal.ofReal c • volume.map embedH)) :=
    hm.append e h_join h_definite (ae_smul_measure (ae_map_mul_eq (by fun_prop) h_embed) _)
  have h_const : volU 𝔰.r / volU 𝔰.k / 2 ^ (2 * 𝔰.ϱ + 1) =
      c⁻¹ * (volU (card 𝔰.BesselIndex) / 2 ^ card 𝔰.BesselIndex) := by
    rw [show 𝔰.r = card 𝔰.BesselIndex by simp,
      show card 𝔰.BesselIndex = 2 * 𝔰.ϱ + 1 + 𝔰.k by simp +arith]
    simp [c, pow_add, field]
  calc m ∗ₘ volume.map embedH
      = ENNReal.ofReal c⁻¹ • (m ∗ₘ (ENNReal.ofReal c • volume.map embedH)) := by
        simp [mconv_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hc).le, hc.ne']
    _ ≤ ENNReal.ofReal c⁻¹ •
        ENNReal.ofReal (volU (card 𝔰.BesselIndex) / 2 ^ card 𝔰.BesselIndex) • volume := by
        gcongr
        exact h_basis.le_haar
    _ = _ := by rw [h_const, smul_smul, ENNReal.ofReal_mul (by positivity)]

/-! ### Coordinates adapted to the frame -/

/-! ### Frames -/

end New.RealPlace

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.SchurBound
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Traces and L² bounds for Bessel functions

This file collects tools for estimating integrals of Bessel functions. It writes σ(u) + conj σ(u⁻¹),
for the sum σ(u) of simple root entries, as a trace against a fixed matrix. It proves abstract `L²`
bounds for convolutions on a unimodular group, and shows that norms of Bessel functions are
invariant under the Bessel subgroup `S = New.Shape.Form.besselS`.

## Main definitions and results

* `New.Filling.besselCharMatrix`, `New.Filling.trace_besselCharMatrix_mul`: a fixed matrix C with
  tr(C u) = σ(u) + conj σ(u⁻¹) for every isometry u of the form `New.Shape.Form.splitGram`.
* `New.IsBoundedMeasurable.integral_inner_translate`: if `F * ψ = F` for an idempotent kernel `ψ`
  with `ψ 1 = d`, the inner products of the right translates of `F` are values of `ψ / d` times
  `‖F‖²`.
* `New.IsIdempotentKernel.enorm_integral_convolve_sq_le`: Schur's bound for a family of vectors of a
  Hilbert space with these inner products.
* `New.IsBoundedMeasurable.lintegral_sq_convolve_convolve_le`: the bound for `F * x` convolved once
  more with an integrable function.
* `New.IsBesselFunction.enorm_besselS_mul`: the norm of `W (s y)` equals that of `W y` for `s` in
  `S`.

Notions from other files:
* `New.convolve F x`: The function `y ↦ ∫ x a⁻¹ • F (y * a)`.
* `New.IsIdempotentKernel ψ`: `ψ` is continuous and integrable, `ψ g⁻¹ = conj (ψ g)`, `ψ 1 ≠ 0`,
  and `ψ * δ_t * ψ = (ψ t⁻¹ / ψ 1) ψ`.
* `New.orbitMeasure ρ volume`: A measure on `G` against which a left `S`-invariant function has the
  same integral as on `S \ G`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure` and `Lib.DiscreteSeries.CuspKernel` for
sources.
-/

/-!
## The sum of the simple root entries as a trace against a fixed matrix

Let σ(u) = `New.simpleRootSum` u be the sum of the entries of u just above the diagonal on the frame
(e_0, …, e_{ϱ-1}, z) (`New.Shape.besselFrame`). Here A is a commutative star ring.
-/

/-!
## Schur orthogonality and L² bounds for convolutions

Let `G` be a unimodular group. Write `F * x` for `New.convolve F x`, the function
`y ↦ ∫ x a⁻¹ • F (y * a)`.
-/

/-!
## Left invariance of norms of Bessel functions under the Bessel subgroup

A Bessel function (`New.IsBesselFunction rep W`) is a bounded strongly measurable vector-valued
function on `New.Shape.G₁` that transforms on the left by a character under the unipotent group
`New.Shape.Form.besselU` and by the unitary representation `rep` under `New.RealPlace.embedH`.
Together these generate the Bessel subgroup `S = New.Shape.Form.besselS`.
-/

namespace New.IsBesselFunction

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.RealPlace

variable {𝔰 : Shape} {I : Type*} [Fintype I] [DecidableEq I]
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ} {W : 𝔰.G₁ → EuclideanSpace ℂ I}

/-- For `s` in the Bessel subgroup `besselS` and a Bessel function `W` (a bounded function with
values in a unitary representation that transforms under `besselS`), replacing `g` by `s * g` does
not change the norm of a weighted integral of right translates of `W`. -/
lemma enorm_integral_besselS_mul (hW : IsBesselFunction rep W) {s : 𝔰.G₁} (hs : s ∈ besselS)
    (β : 𝔰.G₁ → ℂ) (g : 𝔰.G₁) {μ : Measure 𝔰.G₁} :
    ‖∫ y : 𝔰.G₁, β y • W (s * g * y) ∂μ‖ₑ = ‖∫ y : 𝔰.G₁, β y • W (g * y) ∂μ‖ₑ := by
  -- `s = u * toBesselH 𝔰 1 h` changes `W` by a scalar of norm one and by the unitary operator
  -- `A = rep h`.
  obtain ⟨u, hu, h, rfl⟩ := exists_besselU_mul_toBesselH hs isUnit_one
  let A : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ I :=
    (Unitary.linearIsometryEquiv (DiscreteSeries.besselValueRep rep h)).toLinearIsometry
  have h_transl (y : 𝔰.G₁) :
      W (u * toBesselH 𝔰 1 h * g * y) = wave (simpleRootSum u) • A (W (g * y)) := by
    rw [mul_assoc, mul_assoc, hW.map_unipotent_mul u hu]
    -- `toBesselH 𝔰 1` is `embedH` and `A` is `rep h` by definition.
    exact congrArg _ (hW.map_unitary_mul h (g * y))
  calc ‖∫ y : 𝔰.G₁, β y • W (u * toBesselH 𝔰 1 h * g * y) ∂μ‖ₑ
    _ = ‖wave (simpleRootSum u) • ∫ y : 𝔰.G₁, A (β y • W (g * y)) ∂μ‖ₑ := by
      simp only [h_transl, map_smul, smul_comm (β _), integral_smul]
    _ = ‖∫ y : 𝔰.G₁, A (β y • W (g * y)) ∂μ‖ₑ := by simp [← ofReal_norm, norm_smul]
    _ = ‖∫ y : 𝔰.G₁, β y • W (g * y) ∂μ‖ₑ := by rw [A.integral_comp_comm, A.enorm_map]

/-- The norm of a Bessel function `W` is invariant under left multiplication by the Bessel
subgroup. -/
lemma enorm_besselS_mul (hW : IsBesselFunction rep W) {s : 𝔰.G₁} (hs : s ∈ besselS)
    (y : 𝔰.G₁) : ‖W (s * y)‖ₑ = ‖W y‖ₑ := by
  -- the case of a unit mass at `1`
  simpa using hW.enorm_integral_besselS_mul hs 1 y (μ := .dirac 1)

end New.IsBesselFunction
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorFibre
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Measures of a floor below fibre measures, at the place ℂ

The group `New.Shape.G₁` is the unitary group of the complex form `h` (Gram matrix `𝔰.J₁`) with
basis `e_a`, `x_i` (`i : κ`), `z`, `e*_a`: `ϱ` hyperbolic pairs `e_a, e*_a`, the `x_i` orthonormal
and `h(z, z) = -1`. The pair of index `a` has floor `a`, `z` has floor `ϱ` and the `x_i` have floor
`ϱ + 1` (`New.Floors.FloorGroups.floorOf`); `V_b`, for a floor `b : Fin 𝔰.n` (so `b ≤ ϱ`), is
spanned by the basis vectors of floor at least `b`; `oppositeIndex` exchanges the indices of `e_a`
and `e*_a`.

A vector `y` is chosen with given products with earlier basis vectors and with a given norm
`h(y, y)`. Here `New.LeFibreMeasure μ ν π b l` says that the measure `l` is at most the fibre
measure `dμ / dν` of the map `π` over the point `b`.

## Main definitions and results

* `New.Floors.leFibreMeasure_frameVector`: for the frame vector of a floor, half the quadric measure
  of the floor is at most the fibre measure.
* `New.Floors.leFibreMeasure_dualVector`: for the dual vector, half the measure of the Heisenberg
  group of the floor is at most the fibre measure.

The factor one half arises because these measures are quotients by `d(h(y, y) / 2)`. The last
section proves that the measures of the Heisenberg groups are invariant under inversion, as is the
Haar measure of the unitary group of the span of the `x_i`, carried into `G₁`.

Notions from other files:
* `New.Floors.HyperbolicBasis.floorQuadricMeasure`: The measure on a quadric in V_b: the image of
  `New.Floors.Place.quadricMeasure` with parameter β under the basis `F.floorBasis b`.
* `New.Floors.Place.heisenbergMeasure`: The measure on the Heisenberg group of floor `a`: the image
  of `dv` times the skew measure under the map that sends `(v, β)` to the isometry with
  `e*_a ↦ e*_a + v + (β - h(v, v) / 2) e_a`. For `a ≥ ϱ` it is the unit mass at `1`.
* `New.Shape.besselFrame`: The frame `(e_0, …, e_(ϱ-1), z)`, with one vector on each floor up to
  `ϱ`.
* `New.Floors.complexPlace`: The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure
  under `r ↦ r i`, modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant `c = π ^ 2`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.RealPlace _root_.GRHReadable.New.Floors.FloorGroups

variable {𝔰 : Shape}

/-! ### Linear conditions and quadrics -/

/-- For the matrix `inclMatrix ℂ f` of the map that sends the basis vector at `a` to the one at
`f a`, the image of a vector `(t, v)` under the matrix of `f ⊕ g` is the sum of the images of
`t` and `v`. -/
lemma inclMatrix_sumElim_mulVec {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι]
    (f : α → ι) (g : β → ι) (t : α → ℂ) (v : β → ℂ) :
    inclMatrix ℂ (Sum.elim f g) *ᵥ Sum.elim t v = inclMatrix ℂ f *ᵥ t + inclMatrix ℂ g *ᵥ v :=
  funext fun _ ↦ Fintype.sum_sum_type _

/-- Let `f` and `g` together enumerate the index set `ι`. On the vectors whose coordinates along
`f` are `c`, Lebesgue measure in the coordinates along `g` is at most the fibre measure of
`y ↦ y ∘ f` over `c`. -/
lemma leFibreMeasure_coords {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α]
    [DecidableEq β] [DecidableEq ι] {f : α → ι} {g : β → ι} (hf : f.Injective)
    (hg : g.Injective) (h_compl : Set.range g = (Set.range f)ᶜ) (c : α → ℂ) :
    LeFibreMeasure volume volume (fun y : ι → ℂ ↦ y ∘ f) c
      (volume.map fun v : β → ℂ ↦ inclMatrix ℂ f *ᵥ c + inclMatrix ℂ g *ᵥ v) := by
  have h_ne (a : α) (b : β) : f a ≠ g b := fun h ↦ h_compl.subset ⟨b, rfl⟩ ⟨a, h⟩
  have h_bij : (Sum.elim f g).Bijective := by
    refine ⟨hf.sumElim hg h_ne, Set.range_eq_univ.1 ?_⟩
    rw [Set.Sum.elim_range, h_compl, Set.union_compl_self]
  let φ (p : (α → ℂ) × (β → ℂ)) : ι → ℂ := inclMatrix ℂ f *ᵥ p.1 + inclMatrix ℂ g *ᵥ p.2
  have h_vol : MeasurePreserving φ := by
    simp only [φ, ← inclMatrix_sumElim_mulVec]
    exact (measurePreserving_inclMatrix (.ofBijective _ h_bij)).comp measurePreserving_sumElim
  have h_fibre (t : α → ℂ) (v : β → ℂ) : φ (t, v) ∘ f = t := by
    ext a
    simp [φ, inclMatrix, mulVec, dotProduct, one_apply, hf.eq_iff, h_ne a]
  exact .of_measurePreserving h_vol (by fun_prop) h_fibre
    fun _ ↦ Continuous.continuousAt (by fun_prop)

lemma involutive_oppositeIndex : (oppositeIndex (𝔰 := 𝔰)).Involutive :=
  oppositeIndex_oppositeIndex

/-- The image of the indices with property `p` under the involution `oppositeIndex`, which
exchanges `e_a` with `e*_a`, consists of the indices whose opposite has property `p`. -/
lemma range_oppositeIndex_val (p : 𝔰.BesselIndex → Prop) :
    (Set.range fun i : Subtype p ↦ oppositeIndex i.1) =
      {i : 𝔰.BesselIndex | p (oppositeIndex i)} := by
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    simpa [involutive_oppositeIndex j.1] using j.2
  · exact fun hi ↦ ⟨⟨oppositeIndex i, hi⟩, involutive_oppositeIndex i⟩

/-! ### Inversion -/

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.SphereFibres
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- If the entries of a vector of ℂ^κ have modulus at most R, then its squared norm is at most
|κ| R². -/
lemma re_star_dotProduct_self_le {κ : Type} [Fintype κ] {y : κ → ℂ} {R : ℝ}
    (h_le : ∀ i : κ, ‖y i‖ ≤ R) : (star y ⬝ᵥ y).re ≤ card κ * R ^ 2 :=
  calc (star y ⬝ᵥ y).re = ∑ i : κ, ‖y i‖ ^ 2 := by
        simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
    _ ≤ ∑ _ : κ, R ^ 2 := by
        gcongr with i
        exact h_le i
    _ = card κ * R ^ 2 := by simp

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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
/-- Let `Φ` have the complex derivative `D` at `1`, and let `φ` be a complex linear form. If for
every `Y` in the Lie algebra `unitaryLie (signMatrix ε)` of `U(diag ε)` whose one-parameter group
`expU (t • Y)` lies in `New.maxCompactU ε` the derivative of `t ↦ Φ (exp (t • Y))` at `0` is `φ Y`,
then `D` and `φ` agree on the block diagonal matrices `New.blockDiagAlg ε`. -/
theorem fderiv_eq_on_blockDiagAlg {Φ : Matrix n n ℂ → ℂ} {D : Matrix n n ℂ →L[ℂ] ℂ}
    (hΦ : HasFDerivAt Φ D 1) (φ : Matrix n n ℂ →ₗ[ℂ] ℂ)
    (h_deriv : ∀ Y : unitaryLie (signMatrix ε),
      (∀ t : ℝ, expU (t • Y) ∈ maxCompactU ε) →
      deriv (fun t : ℝ ↦ Φ (exp (t • Y.val))) (0 : ℝ) = φ Y.val)
    {x : Matrix n n ℂ} (hx_mem : x ∈ blockDiagAlg ε) :
    D x = φ x := by
  -- Every `x` is `Y₁ + i Y₂` with `Y₁, Y₂` in the Lie algebra of `U(diag ε)`, block diagonal if
  -- `x` is; both sides are `ℂ`-linear, so it is enough to compare them on such `Y`.
  have h_lie (Y : unitaryLie (signMatrix ε)) (hY : Y.val ∈ blockDiagAlg ε) :
      D Y.val = φ Y.val := by
    have h_mem (t : ℝ) : expU (t • Y) ∈ maxCompactU ε := by
      rw [mem_maxCompactU, mem_blockDiagAlg_iff_commute]
      exact ((mem_blockDiagAlg_iff_commute.mp hY).smul_right t).exp_right
    -- chain rule along the curve `t ↦ exp (t • Y)`, which starts at `1` with velocity `Y`
    rw [← h_deriv Y h_mem]
    exact ((hΦ.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using hasDerivAt_exp_smul_const Y.val (0 : ℝ)) (by simp)).deriv.symm
  have h_part (y : Matrix n n ℂ) (hy : y ∈ blockDiagAlg ε) :
      D (unitaryLiePart ε y).val = φ (unitaryLiePart ε y).val := by
    refine h_lie _ (mem_blockDiagAlg.mpr fun i j h_sign ↦ ?_)
    simp [unitaryLiePart, signMatrix, inv_diagonal, mem_blockDiagAlg.mp hy i j h_sign,
      mem_blockDiagAlg.mp hy j i h_sign.symm]
  rw [eq_unitaryLiePart_add_I_smul ε x, map_add, map_add, map_smul, map_smul, h_part x hx_mem,
    h_part _ (Subalgebra.smul_mem _ hx_mem _)]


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
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeGL
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

section

variable (n : Type*)
  {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  (w : FinPlace E) [CommRing A] [AddCommGroup W] [Module A W]

/-! ### Congruence subgroups of GL_n(O_w) -/

/-- The subgroup of GL_n(O_w) of matrices congruent to 1 modulo 𝔭^(m+1), 𝔭 the maximal ideal of
O_w. -/
def localCongruence (m : ℕ) : Subgroup (GL n (LocField w)) :=
  congruenceGL (v.leSubmodule (exp (-m.succ))) id

end

variable {n : Type*} {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  {w : FinPlace E} [CommRing A] [AddCommGroup W] [Module A W]
  {π : Representation A (GL n (LocField w)) W} {j : ℕ} {g : GL n (LocField w)} {i : ℕ}
  {g' : GL n (LocField w)} {m : Type*} {ϖ : (LocField w)ˣ} {z : Matrix m n (LocField w)}
  (U : Submodule (ResField w) (n → ResField w))

attribute [local simp] WithZero.exp_neg

/-- A matrix g lies in `New.localCongruence` n w m exactly when it lies in GL_n(O_w) and every
entry of g - 1 has valuation at most exp (-(m + 1)), that is, lies in 𝔭^(m+1). -/
lemma mem_localCongruence {m : ℕ} :
    g ∈ localCongruence n w m ↔
      g ∈ intGL n v.integer ∧ ∀ a b : n, v ((g.val - 1) a b) ≤ exp (-(m.succ : ℤ)) :=
  Iff.rfl

/-- The first congruence subgroup is the kernel of the reduction of GL_n(O_w). -/
lemma mem_localCongruence_zero :
    g ∈ localCongruence n w 0 ↔ ∃ h : g ∈ intGL n v.integer, reduceGL ⟨g, h⟩ = 1 := by
  calc g ∈ localCongruence n w 0
      ↔ ∃ _ : g ∈ intGL n v.integer, ∀ a b : n, v ((g.val - 1) a b) ≤ exp (-((0 : ℕ).succ : ℤ)) :=
        exists_prop.symm
    _ ↔ ∃ h_int : g ∈ intGL n v.integer, reduceGL ⟨g, h_int⟩ = 1 := by
        refine exists_congr fun h_int ↦ ?_
        -- The reduction is `1` iff each entry of `g - 1` has residue `0` (`intGL.map_eq_one`),
        -- that is, valuation `< 1`, which is `≤ exp (-1)`.
        refine (intGL.map_eq_one.trans (forall₂_congr fun a b ↦ ?_)).symm
        refine residue_eq_zero_iff_valuation_lt_one.trans ?_
        simp [← lt_mul_exp_iff_le]

/-- Every neighbourhood s of 1 contains, for all sufficiently large m, the group
`New.localCongruence` of matrices congruent to 1 modulo 𝔭^(m+1), 𝔭 the prime at w. -/
lemma eventually_localCongruence_subset {s : Set (GL n (LocField w))} (hs : s ∈ nhds 1) :
    ∀ᶠ m : ℕ in Filter.atTop, (localCongruence n w m : Set (GL n (LocField w))) ⊆ s := by
  -- It suffices that the levels `𝔭 ^ (m + 1)` eventually lie in each basic ball around `0`.
  refine eventually_congruenceGL_subset
    ((hasBasis_nhds_zero _ _).smallSets.tendsto_right_iff.mpr fun γ _ ↦ ?_) hs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, exp (-(N : ℤ)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val :=
    exists_exp_neg_natCast_lt (by simp)
  filter_upwards [Filter.eventually_ge_atTop N] with m hm x hx
  have h_exp : exp (-(m.succ : ℤ)) ≤ exp (-(N : ℤ)) := by grind [exp_le_exp]
  exact v.restrict_lt_iff_lt_embedding.mpr ((hx.trans h_exp).trans_lt hN)

/-- Lifting the exponent in GL_n(E_w): if the natural number q lies in the prime 𝔭 of w and
g ≡ 1 mod 𝔭, then g^(q^k) ≡ 1 mod 𝔭^(k+1). -/
lemma pow_pow_mem_localCongruence {q : ℕ} (hq : (q : NumberField.RingOfIntegers E) ∈ w.asIdeal)
    (hg_zero : g ∈ localCongruence n w 0) (k : ℕ) :
    g ^ q ^ k ∈ localCongruence n w k := by
  induction k with
  | zero => simpa using hg_zero
  | succ k ih =>
    obtain ⟨hg_int, -⟩ := mem_localCongruence.mp hg_zero
    refine mem_localCongruence.mpr ⟨pow_mem hg_int _, fun a b ↦ ?_⟩
    -- With `x = g ^ q ^ k`, factor `x ^ q - 1 = (x - 1) * ∑ l < q, x ^ l`. The first factor lies in
    -- `𝔭 ^ (k + 1)` by induction, so the entries of the second must be shown to lie in `𝔭`.
    have h_factor : (g ^ q ^ (k + 1)).val - 1 =
        ((g ^ q ^ k).val - 1) * ∑ l ∈ range q, (g ^ q ^ k).val ^ l := by
      rw [mul_geom_sum, ← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_succ]
    have h_exp : exp (-((k + 1).succ : ℤ)) = exp (-(k.succ : ℤ)) * exp (-1) := by
      rw [← exp_add]
      grind
    rw [h_factor, h_exp]
    refine v_matrix_mul_le (mem_localCongruence.mp ih).right (fun a b ↦ ?_) a b
    -- Indeed `∑ l < q, x ^ l = ∑ l < q, (x ^ l - 1) + q • 1`, with `x ^ l ≡ 1 mod 𝔭` and `q ∈ 𝔭`.
    let P : Submodule v.integer (LocField w) := v.leSubmodule (exp (-1))
    have h_sum : ∑ l ∈ range q, (((g ^ q ^ k) ^ l).val - 1) a b ∈ P :=
      sum_mem fun l _ ↦ (pow_mem (pow_mem hg_zero (q ^ k)) l).right a b
    have h_q : (if a = b then (q : LocField w) else 0) ∈ P := by
      simp_all [P, apply_ite, ← lt_mul_exp_iff_le, ← w.intValuation_lt_one_iff_mem,
        ← v_algebraMap_eq_intValuation]
    simpa [P, Matrix.sum_apply, one_apply] using add_mem h_sum h_q

/-! ### Reduction of matrices and the kernel of the reduction -/

/-! ### The double cosets and their parametrisation by subspaces -/

/-! ### The Hecke operators on vectors fixed by GL_n(O_w) -/

/-- Let ϖ be a uniformiser of E_w and n = i + j. Then ϖ x lies in `New.basicDoubleCoset` n w j
exactly when x⁻¹ lies in `New.basicDoubleCoset` n w i: the two integrality conditions are
exchanged, and det (ϖ x) has order n = i + j plus that of det x. -/
lemma scalar_mul_mem_basicDoubleCoset_iff (hϖ : Valued.v ϖ.val = exp (-1))
    (hn : Fintype.card n = i + j) (x : GL n (LocField w)) :
    GeneralLinearGroup.scalar n ϖ * x ∈ basicDoubleCoset n w j ↔
      x⁻¹ ∈ basicDoubleCoset n w i := by
  -- The two integrality conditions trade places: `v (ϖ y) = exp (-1) * v y`. And
  -- `det (ϖ x) = ϖ ^ n * det x`.
  refine Iff.trans ?_ and_left_comm
  have h_entry (y : LocField w) : (exp 1)⁻¹ * Valued.v y ≤ 1 ↔ Valued.v y ≤ exp 1 := by
    simp [field]
  have h_det : (exp (j : ℤ))⁻¹ * (exp (i : ℤ))⁻¹ * Valued.v x.val.det = (exp (j : ℤ))⁻¹ ↔
      Valued.v x⁻¹.val.det = (exp (i : ℤ))⁻¹ := by
    simp [field]
  -- `coe_units_inv` is left out so that `(ϖ x)⁻¹` stays a unit, whose determinant `← map_inv`
  -- reads.
  simp [basicDoubleCoset, -coe_units_inv, ← map_inv, hϖ, hn, h_entry, h_det]

/-- Let ϖ be a uniformiser of E_w, n = i + j, and x fixed by GL_n(O_w). Acting on x by the
indicator of the inverse of the double coset of T_i and then by the scalar matrix ϖ gives
T_j x. -/
lemma heckeGL_dual {x : W} (hx : x ∈ levelSpace (A := A) π (localIntGL n w))
    (hϖ : v ϖ.val = exp (-1)) (hn : Fintype.card n = i + j) :
    π (GeneralLinearGroup.scalar n ϖ)
        (heckeFun π (localIntGL n w) (fun g : GL n (LocField w) ↦
          (basicDoubleCoset n w i).indicator 1 g⁻¹)
          x) =
      heckeGL π j x := by
  classical
  -- Acting by `ϖ⁻¹` on `T_j x` translates the indicator function of `New.basicDoubleCoset` n w j
  -- by `ϖ`, which turns it into `g ↦ 1_D(g⁻¹)`, D = `New.basicDoubleCoset` n w i.
  have h_right_inv (g : GL n (LocField w)) (k : localIntGL n w) :
      (basicDoubleCoset n w j).indicator (1 : GL n (LocField w) → A) (g * k) =
        (basicDoubleCoset n w j).indicator 1 g := by
    simp
  have h_indicator :
      (fun g : GL n (LocField w) ↦
        (basicDoubleCoset n w j).indicator (1 : GL n (LocField w) → A) ((.scalar n ϖ)⁻¹⁻¹ * g)) =
        fun g ↦ (basicDoubleCoset n w i).indicator 1 g⁻¹ := by
    simp [indicator_apply, scalar_mul_mem_basicDoubleCoset_iff hϖ hn]
  have h_shift :
      heckeFun π (localIntGL n w) (fun g ↦ (basicDoubleCoset n w i).indicator 1 g⁻¹) x =
        π (.scalar n ϖ)⁻¹ (heckeGL π j x) := by
    rw [← h_indicator, heckeGL]
    exact heckeFun_comp_inv_mul (isHeckeFunction_basicDoubleCoset j).left h_right_inv hx
      (.scalar n ϖ)⁻¹
  rw [eq_comm, ← π.inv_apply_eq_iff]
  exact h_shift.symm

end New

end HeckeGL

/-! ## Local criteria for principal level and block embeddings -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.HodgeTateForms
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Semilinear forms of given weight: independence, finiteness, and jumps read off a basis

`New.Period.hodgeTateMaps ρ γ u` is the `PadicAlgCl p`-space of `γ`-semilinear maps `f : T → ℂ_[p]`
with `f (ρ g x) = χ(g) ^ (-u) • toGp g • f x` for `g` near `1`. Here `toGp` is the map to `Gp p`
given by the instance `[OverGp Γ p]`, and the instance `[ThePrime p]` fixes `p` as a prime. For
`toGp` of open image and `T` finite over `R`:
* `New.Period.hodgeTateMaps.mem_span_same_weight`: a map of weight `u` in the `ℂ_[p]`-span of maps
  `f i` of weights `k i` lies in the `PadicAlgCl p`-span of those with `k i = u`;
* `New.Period.finite_hodgeTateMaps`: each space has finite dimension;
* `New.Period.hasJumps_of_basis`: the weights of a `ℂ_[p]`-basis of such maps are the jumps
  (`New.Period.HasJumps`).

The input is that an element of `ℂ_[p]` fixed near `1` is algebraic, and is zero if it is fixed
after twisting by a nonzero power of `χ`.

Notions from other files:
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along `toGp : Γ → G_p` of the filter
  of neighbourhoods of the identity.
* `New.cyclotomicGp`: The p-adic cyclotomic character χ of G_p = Gal(Q̄_p over Q_p) (`New.Gp`); for
  `g : Γ`, `χ g` means χ applied to `toGp g`.
* `New.Period.jump`, `New.Period.HasJumps`: the multiplicity of the jump u is the dimension over
  `PadicAlgCl p` of `hodgeTateMaps ρ γ u`; a multiset J of integers gives the jumps if each u occurs
  in J with that multiplicity.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

namespace New.Period

open _root_.Filter _root_.Module _root_.Submodule _root_.LinearMap _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Set _root_.Set _root_.RingHomClass _root_.FaithfulSMul

variable {p : ℕ} [ThePrime p] {Γ R T : Type*}
  {ι : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [OverGp Γ p]
  {ρ : Representation R Γ T} {γ : R →ₐ[ℤ_[p]] ℂ_[p]}

/-- Let R be algebraic over Z_p and let the s_i, for i in an index type ι, span T over R. If a
γ-semilinear f: T → C_p satisfies f(g s_i) = χ(g)^(−u)·g f(s_i) for g near 1, for each i, then f
lies in `New.Period.hodgeTateMaps` for u. -/
lemma mem_hodgeTateMaps_of_span [Algebra.IsAlgebraic ℤ_[p] R] {ι : Sort*} {s : ι → T}
    (hs : span R (Set.range s) = ⊤) {f : T →ₛₗ[toRingHom γ] ℂ_[p]} {u : ℤ}
    (h_gen : ∀ i : ι,
      ∀ᶠ g : Γ in nearOne Γ, f (ρ g (s i)) = (χ g ^ (-u)).val • toGp g • f (s i)) :
    f ∈ hodgeTateMaps ρ γ u := by
  show ∀ x : T, ∀ᶠ g : Γ in nearOne Γ, f (ρ g x) = (χ g ^ (-u)).val • toGp g • f x
  intro x
  obtain ⟨δ, hδ⟩ := exists_algHom_lift γ
  induction eq_top_iff'.mp hs x using span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact h_gen i
  | zero => simp
  | add y z _ _ hy hz => filter_upwards [hy, hz] with g hgy hgz using by simp [hgy, hgz]
  | smul r y _ hy =>
    -- the scalar `γ r = δ r` is algebraic, so it is fixed by `toGp g` for `g` near 1
    filter_upwards [hy, eventually_nearOne_apply_eq Γ (δ r)] with g hgy h_fix
    simp [hgy, hδ, smul_coe_Cp, h_fix]

end New.Period
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.HodgeTateJumps
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

/-!
## Hodge–Tate frames and jumps of potentially crystalline modules

For `ρ` potentially crystalline (`New.Period.IsPotentiallyCrystalline`) on a free `R`-module with
basis `e`, with `R` algebraic over `ℤ_[p]` and `toGp` of open image, the Hodge–Tate decomposition is
written in matrices.

The frame is the image under θ (`New.Period.thetaBdR`) of a basis adapted to the Hodge filtration
(`New.Period.exists_isHodgeFrame`).
-/

section HodgeTateFrame

open _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.LinearMap

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Algebra.IsAlgebraic ℤ_[p] R] [OverGp Γ p] {ρ : Representation R Γ T}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι R T)

/-- Let `R` be algebraic over `ℤ_[p]` and `e` a finite basis of `T`. Let `Q` be invertible over
`ℂ_[p]` with `Q · γ(ρ g) = diag (χ(g) ^ (-k i)) · g(Q)` for `g` near `1`, where `ρ g` is written
as a matrix in the basis `e`. Then the `k i` are the jumps of `ρ` at `γ`, and the `γ`-semilinear
forms whose values on `e` are the rows of `Q` form a basis, the `i`-th in
`New.Period.hodgeTateMaps` for the weight `k i`. -/
lemma hasJumps_of_rows {γ : R →ₐ[ℤ_[p]] ℂ_[p]} (Q : GL ι ℂ_[p]) (k : ι → ℤ)
    (h_rows : ∀ᶠ g : Γ in nearOne Γ, ∀ i l : ι,
      ((Q : Matrix ι ι ℂ_[p]) * ((ρ g).toMatrix e e).map γ) i l =
        ((χ g ^ (-k i) : ℤ_[p]ˣ) : ℤ_[p]) • toGp g • Q i l) :
    HasJumps ρ γ (univ.val.map k) ∧
    ∃ b : Basis ι ℂ_[p] (T →ₛₗ[(γ : R →+* ℂ_[p])] ℂ_[p]),
      (∀ i : ι, b i ∈ hodgeTateMaps ρ γ (k i)) ∧ ∀ i l : ι, b i (e l) = Q i l := by
  classical
  -- `b i` is the semilinear form whose values on the basis `e` are the `i`-th row of `Q`.
  let b : Basis ι ℂ_[p] (T →ₛₗ[(γ : R →+* ℂ_[p])] ℂ_[p]) :=
    (basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_iff_isUnit.2 Q.isUnit)).map
      (evalOnBasis (γ := γ) e).symm
  have h_val (i l : ι) : b i (e l) = Q i l := by
    change evalOnBasis e (b i) l = Q i l
    simp [b]
  -- The Hodge–Tate condition may be checked on `e`, where it is the hypothesis `h_rows`.
  have h_mem (i : ι) : b i ∈ hodgeTateMaps ρ γ (k i) := by
    refine mem_hodgeTateMaps_of_span e.span_eq fun l ↦ h_rows.mono fun g hg ↦ ?_
    have h_expand : ρ g (e l) = ∑ j : ι, (ρ g).toMatrix e e j l • e j := by
      simp only [LinearMap.toMatrix_apply, e.sum_repr]
    rw [h_expand]
    simpa [h_val, mul_apply, mul_comm] using hg i l
  exact ⟨hasJumps_of_basis (F := .of_basis e) h_mem, b, h_mem, h_val⟩

variable [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]

/-- For `toGp` with open image and `R` algebraic over ℤ_p, the Hodge–Tate frame of a potentially
crystalline `ρ` along `γ`: an invertible matrix `P` over `ℂ_[p]` and integers `k i` such that (a)
near `1` the columns of `P` are Hodge–Tate vectors of weights `k` for the matrix of `ρ g` in the
basis `e`; (b) the `k i` are the jumps of `ρ` at `γ`; (c) the semilinear maps whose values on `e`
are the rows of `P⁻¹` form a basis, the `i`-th of weight `k i`. -/
lemma IsPotentiallyCrystalline.exists_isHodgeTateFrame (h : IsPotentiallyCrystalline ρ)
    (γ : R →ₐ[ℤ_[p]] ℂ_[p]) :
    ∃ P : GL ι ℂ_[p], ∃ k : ι → ℤ,
      -- (a)
      (∀ᶠ g : Γ in nearOne Γ,
        IsHodgeTateFrame (((ρ g).toMatrix e e).map γ) (P : Matrix ι ι ℂ_[p]) k (toGp g)) ∧
      -- (b)
      HasJumps ρ γ (univ.val.map k) ∧
      -- (c)
      ∃ b : Basis ι ℂ_[p] (T →ₛₗ[(γ : R →+* ℂ_[p])] ℂ_[p]),
        (∀ i : ι, b i ∈ hodgeTateMaps ρ γ (k i)) ∧ ∀ i l : ι, b i (e l) = P⁻¹ i l := by
  -- Lift `γ` to `δ` with algebraic values, and take a basis `U` of invariant vectors over `BdR`.
  obtain ⟨δ, hδ⟩ : ∃ δ : R →ₐ[ℤ_[p]] PadicAlgCl p, ∀ r, γ r = δ r := exists_algHom_lift γ
  obtain ⟨U, hU⟩ : ∃ U : GL ι BdR, ∀ i : ι, ∀ᶠ g : Γ in nearOne Γ,
      (((ρ g).toMatrix e e).map δ).map (algebraMap (PadicAlgCl p) BdR) *ᵥ
        toGp g • (U : Matrix ι ι BdR).col i = (U : Matrix ι ι BdR).col i :=
    exists_GL_col_mem_of_span _ (h.top_le_span_fixed e δ)
  -- The Hodge frame `hodgeMatrix W k` is still invariant, with `W` invertible over `BdRPlus`.
  obtain ⟨Y, W, k, h_hodge⟩ : ∃ (Y : SpecialLinearGroup ι (PadicAlgCl p))
      (W : Matrix ι ι BdRPlus) (k : ι → ℤ),
      IsHodgeFrame (nearOne Γ) (fun g : Γ ↦ ((ρ g).toMatrix e e).map δ) (U : Matrix ι ι BdR)
        Y W k :=
    exists_isHodgeFrame Γ le_rfl U.isUnit ((eventually_all.2 hU).mono fun _ ↦ ext_col)
  -- The image of `W` under `thetaBdR` is the required matrix.
  let P : GL ι ℂ_[p] := .map thetaBdR h_hodge.isUnit.unit
  have h_frame : ∀ᶠ g : Γ in nearOne Γ,
      IsHodgeTateFrame (((ρ g).toMatrix e e).map γ) (P : Matrix ι ι ℂ_[p]) k (toGp g) := by
    rw [funext hδ]
    exact h_hodge.eventually_mul_smul_eq.mono fun _ ↦ isHodgeTateFrame_of_hodgeMatrix
  exact ⟨P, k, h_frame, hasJumps_of_rows e P⁻¹ k
    (h_frame.mono fun _ ↦ inv_mul_apply_of_isHodgeTateFrame)⟩

end HodgeTateFrame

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
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Regularity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period.Bmax end GRHReadable.New.Period.Bmax
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Regularity of B_max, closure of admissibility, and crystalline descent from inertia

This file proves the regularity of the period ring `B = New.Period.Bmax` and shows that
representations admissible along a filter have bases of fixed elements. It proves closure
properties of crystalline and potentially crystalline representations under subobjects, quotients
of tensor products and twisted duals. It also shows that a potentially crystalline representation
is crystalline when the linear Frobenius operators are trivial on inertia.

## Main definitions and results

* `New.Period.fontaine_regularity`, `New.Period.IsAdmissible.exists_basis`: regularity of `B`; bases
  of fixed elements.
* `New.Period.IsAdmissible.of_jointly_injective`, `New.Period.IsKilledBy.of_jointly_injective`:
  subobjects of finite sums.
* `New.Period.linearFrob_apply`, `New.Period.linearFrob_mul`,
  `New.Period.linearFrob_twist_cyclotomicGp`,
  `New.Period.IsPotentiallyCrystalline.eventually_linearFrob_eq_one`: the operators are
  multiplicative and change by a power of `p` under Tate twists. They are trivial on inertia near
  `1` if `T` is finite free.
* `New.Period.IsAdmissible.of_bilinear`, `New.Period.linearFrob_baseChangePairing`: quotients of
  tensor products.
* `New.Period.IsAdmissible.of_pairing`: twisted duals.
* `New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: descent from inertia.

Notions from other files:
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along j: Γ → G_p of the filter of
  neighbourhoods of the identity.
* `New.Period.IsWeilPair`: (s, m) is a Weil pair if s acts on the residue field of the integers of
  Q̄_p as x ↦ x^(1/p^m); m = 0 means that s is in inertia.

## Relation to the literature

Known result: Potentially crystalline representations, Hodge–Tate weights and Weil–Deligne
Frobenius. Here the representations are abstract modules over any p-adic coefficient ring, with
Colmez's B_max as period ring and "crystalline" defined by the invariants spanning. Polynomials
killing one linear Frobenius replace the Weil–Deligne representation. Source: J.-M. Fontaine,
Représentations p-adiques semi-stables (Exp. III §1, §5) and Représentations l-adiques
potentiellement semi-stables (Exp. VIII 2.3), Astérisque 223 (1994); O. Brinon, B. Conrad, CMI
Summer School notes on p-adic Hodge theory (2009), 2.3.1, 5.2.1, 6.3, 9.1–9.3.

See also `Lib.PadicHodge.PeriodRings.DeRhamPeriods` and `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

/-!
## Closure properties of admissible representations

Closure properties of admissible representations for the period ring `B = New.Period.Bmax`. The
group `Γ` comes with a map `toGp` to `G_p` with open image (`New.Period.OverGp`).
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by `g` along the filter `F`.
`New.Period.IsAdmissible` says that these elements span: this is crystalline for `F = ⊤` and
potentially crystalline (`New.Period.IsPotentiallyCrystalline`) for `F = nearOne Γ`. For a Weil pair
`(s, m)` (`New.Period.IsWeilPair`), `New.Period.linearFrob` is the operator `β` that extends
`φ ^ m s` linearly. `New.Period.IsKilledBy` says that `T` is potentially crystalline and `P(β) = 0`.
-/

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Finsupp _root_.Module _root_.LinearMap _root_.GRHReadable.Function _root_.Function _root_.Polynomial _root_.GRHReadable.New.Lift _root_.Module.Free _root_.GRHReadable.New.Period.Bmax _root_.Multiplicative _root_.Submodule.IsPrincipal _root_.Module.IsPrincipal _root_.Multiset

attribute [local instance low] Fintype.ofFinite

variable {p : ℕ} [ThePrime p]
  {Γ R' : Type*} [Group Γ] [CommRing R'] [Algebra ℤ_[p] R'] [𝒥 : OverGp Γ p]
  {F : Filter Γ} (hF : nearOne Γ ≤ F) {s t : Γ} {m k : ℕ} {R T T' : Type _}
  {T'' : Type} [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T]
  [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T']
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {ι κ : Type*}
  (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (𝒥.toGp s) m) [Finite κ]
  {S : κ → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)]
  {τ : ∀ i : κ, Representation R Γ (S i)} {P : R[X]} (hA : ∀ i : κ, IsAdmissible (τ i) F)
  (f : ∀ i : κ, T' →ₗ[ℤ_[p]] S i)
  (hf : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : T', f i (ρ' g x) = τ i g (f i x))
  (hi : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0)

open _root_.TensorProduct.AlgebraTensorModule in
/-- Let `f i : T' → S i` (`i : κ`, `κ` finite) be `ℤ_[p]`-linear maps that are jointly injective:
only `0` is sent to `0` by all of them. Then the family of base changes `Bmax ⊗ T' → Bmax ⊗ S i`
has a `Bmax`-linear left inverse. -/
lemma exists_leftInverse_baseChange (f : ∀ i : κ, T' →ₗ[ℤ_[p]] S i)
    (h_inj : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0) :
    ∃ Ψ : ((i : κ) → Bmax ⊗[ℤ_[p]] S i) →ₗ[Bmax] Bmax ⊗[ℤ_[p]] T',
      LeftInverse Ψ fun (x : Bmax ⊗[ℤ_[p]] T') (i : κ) ↦ (f i).baseChange Bmax x := by
  classical
  -- By flatness the base change of `LinearMap.pi f` is injective, so it has a `ℚ_[p]`-linear left
  -- inverse; `L y` is its value at `1 ⊗ₜ y`. The retraction is the `Bmax`-linear extension of `L`.
  let Φ : Bmax ⊗[ℤ_[p]] T' →ₗ[ℚ_[p]] Bmax ⊗[ℤ_[p]] ((i : κ) → S i) :=
    AlgebraTensorModule.lTensor ℚ_[p] Bmax (LinearMap.pi f)
  have hΦ : ker Φ = ⊥ := ker_eq_bot.mpr <| Flat.lTensor_preserves_injective_linearMap _ <| by
    simpa [injective_iff_map_eq_zero, funext_iff] using h_inj
  let L : ((i : κ) → S i) →ₗ[ℤ_[p]] Bmax ⊗[ℤ_[p]] T' := AlgebraTensorModule.curry Φ.leftInverse 1
  have hL (y : T') : L (fun i ↦ f i y) = 1 ⊗ₜ y := leftInverse_apply_of_inj hΦ (1 ⊗ₜ y)
  refine ⟨liftBaseChange _ L ∘ₗ piRightInv .., fun x ↦ ?_⟩
  induction x with
  | tmul b y => simp_all [smul_tmul']
  | add x x' hx hx' => simp_all [← Pi.add_def]

section

/-! ### Regularity, bases of fixed elements, subobjects

In this section `hF : nearOne Γ ≤ F`: every property that holds along `F` holds for all `g` with
`toGp g` near `1`. -/

include hF in
/-- Let `hF : nearOne Γ ≤ F`. Let `W` be a submodule of the free `Bmax`-module `ι →₀ Bmax` that is
saturated (`b • w ∈ W` with `b ≠ 0` implies `w ∈ W`) and stable along `F` (`toGp g • v ∈ W`
for `F`-almost all `g`, for each `v ∈ W`). If every element of `W` fixed along `F` lies in
`W'`, then `W ≤ W'`. -/
lemma le_of_fixed_mem_of_saturated {W W' : Submodule Bmax (ι →₀ Bmax)}
    (h_sat : ∀ b ≠ (0 : Bmax), ∀ w : ι →₀ Bmax, b • w ∈ W → w ∈ W)
    (h_stable : ∀ v ∈ W, ∀ᶠ g : Γ in F, toGp g • v ∈ W)
    (h_fixed : ∀ w ∈ W, (∀ᶠ g : Γ in F, toGp g • w = w) → w ∈ W') :
    W ≤ W' := by
  -- By elimination (`le_of_echelon`) it suffices, for `v ≠ 0` in `W` to which all vectors of `W`
  -- supported within `v` are proportional, to find a vector of `W ⊓ W'` supported within `v`
  -- that has a coordinate `1`.
  refine le_of_echelon (LinearEquiv.refl Bmax (ι →₀ Bmax)) fun v hv v_ne h_prop ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k : ι, v k ≠ 0 := ne_iff.mp v_ne
  -- `toGp g • v` lies in `W` and vanishes where `v` does, so it is proportional to `v`.
  have h_smul : ∀ᶠ g : Γ in F, v k • toGp g • v = (toGp g • v k) • v := by
    filter_upwards [h_stable v hv] with g hg
    have h_supp : ∀ i : ι, v i = 0 → (toGp g • v) i = 0 := fun i hi ↦ by simp [hi]
    exact h_prop (toGp g • v) hg h_supp k
  -- Regularity gives `v = v k • u` with `u` fixed; `u ∈ W` by saturation and `u k = 1`.
  obtain ⟨u, hv_eq, h_fix⟩ := fontaine_regularity hF v hk h_smul
  have u_mem : u ∈ W := h_sat (v k) hk u (by rwa [← hv_eq])
  have hv_coord (i : ι) : v i = v k * u i := DFunLike.congr_fun hv_eq i
  have hu_k : u k = 1 := (left_eq_mul₀ hk).mp (hv_coord k)
  have hu_supp (i : ι) (hi : v i = 0) : u i = 0 :=
    (mul_eq_zero_iff_left hk).mp ((hv_coord i).symm.trans hi)
  exact ⟨u, ⟨u_mem, h_fixed u u_mem h_fix⟩, ⟨k, hu_k⟩, hu_supp⟩

/-- Let `F` be a filter on `Γ` with `nearOne Γ ≤ F`, where `nearOne Γ` is the pull-back along `toGp`
of the neighbourhoods of `1` in Gal(Q̄_p/Q_p). Let finitely many representations `τ i` on `S i` be
admissible along `F` (`hA`): the elements of `Bmax ⊗ S i` fixed by `toGp g ⊗ τ i g` for `F`-almost
all `g` span `Bmax ⊗ S i` over `Bmax`. Let `Bmax`-linear maps `Φ i : Bmax ⊗ T' → Bmax ⊗ S i`
commute, for `F`-almost all `g`, with the diagonal actions `b ⊗ x ↦ (toGp g • b) ⊗ ρ' g x` and
`b ⊗ y ↦ (toGp g • b) ⊗ τ i g y`; if `LinearMap.pi Φ` also has a `Bmax`-linear left inverse `Ψ`,
then `ρ'` is admissible along `F` in the same sense. -/
lemma IsAdmissible.of_retraction (hF : nearOne Γ ≤ F) (hA : ∀ i : κ, IsAdmissible (τ i) F)
    (Φ : ∀ i : κ, Bmax ⊗[ℤ_[p]] T' →ₗ[Bmax] Bmax ⊗ S i)
    (hΦ : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : Bmax ⊗[ℤ_[p]] T',
      Φ i (tensorAction Bmax (toGp g) (ρ' g) x) = tensorAction Bmax (toGp g) (τ i g) (Φ i x))
    (Ψ : (∀ i : κ, Bmax ⊗ S i) →ₗ[Bmax] Bmax ⊗[ℤ_[p]] T') (hΨ : LeftInverse Ψ (LinearMap.pi Φ)) :
    IsAdmissible ρ' F := by
  -- Coordinates in bases of fixed elements turn `pi Φ` into an equivariant injection `Θ` into a
  -- free module; its range is saturated because `pi Φ` has a retraction, so
  -- `le_of_fixed_mem_of_saturated` applies.
  have h_bases (i : κ) : ∃ s : Set (fixedPeriods (τ i) Bmax F),
      ∃ v : Basis s Bmax (Bmax ⊗[ℤ_[p]] S i), ∀ j : s, v j ∈ fixedPeriods (τ i) Bmax F :=
    (hA i).exists_basis hF
  choose s v hv using h_bases
  let Θ : Bmax ⊗[ℤ_[p]] T' →ₗ[Bmax] (Σ i : κ, s i) →₀ Bmax :=
    (Pi.basis v).repr.toLinearMap ∘ₗ pi Φ
  have Θ_inj : Injective Θ := by simp [Θ, hΨ.injective]
  have Θ_smul (x : Bmax ⊗[ℤ_[p]] T') :
      ∀ᶠ g : Γ in F, Θ (tensorAction Bmax (toGp g) (ρ' g) x) = toGp g • Θ x := by
    filter_upwards [eventually_all.mpr hΦ, eventually_all.mpr fun i ↦
      eventually_tensorAction_eq (hv i) ((v i).repr (Φ i x))] with g h_eq h_coef
    ext ⟨i, l⟩
    have h_coef_l :
        (v i).repr (tensorAction Bmax (toGp g) (τ i g)
            (linearCombination Bmax (v i) ((v i).repr (Φ i x)))) l =
          (v i).repr (linearCombination Bmax (v i) (toGp g • (v i).repr (Φ i x))) l :=
      DFunLike.congr_fun (congrArg (v i).repr (h_coef i)) l
    simpa [Θ, h_eq] using h_coef_l
  -- The range of `Θ` is the kernel of a linear map, so it is saturated.
  have h_sat : ∀ b ≠ (0 : Bmax), ∀ w : (Σ i : κ, s i) →₀ Bmax,
      b • w ∈ Submodule.map Θ ⊤ → w ∈ Submodule.map Θ ⊤ := by
    simp_all [Θ, range_comp, range_eq_ker_of_leftInverse hΨ]
  have h_stable : ∀ w ∈ Submodule.map Θ ⊤, ∀ᶠ g : Γ in F, toGp g • w ∈ Submodule.map Θ ⊤ := by
    rintro _ ⟨y, -, rfl⟩
    filter_upwards [Θ_smul y] with g hg using ⟨_, trivial, hg⟩
  have h_fixed : ∀ w ∈ Submodule.map Θ ⊤, (∀ᶠ g : Γ in F, toGp g • w = w) →
      w ∈ Submodule.map Θ (span Bmax (fixedPeriods ρ' Bmax F)) := by
    rintro _ ⟨y, -, rfl⟩ h_fix
    have hy_fixed : y ∈ fixedPeriods ρ' Bmax F := by
      filter_upwards [Θ_smul y, h_fix] with g hg hg_fix using Θ_inj (hg.trans hg_fix)
    exact ⟨y, subset_span hy_fixed, rfl⟩
  have h_le : Submodule.map Θ ⊤ ≤ Submodule.map Θ (span Bmax (fixedPeriods ρ' Bmax F)) :=
    le_of_fixed_mem_of_saturated hF h_sat h_stable h_fixed
  exact top_unique ((map_le_map_iff_of_injective Θ_inj ⊤ _).mp h_le)

include hF hA hf hi in
/-- Let `Γ` come with a homomorphism `j : Γ → Gp p` of open image (`OverGp`), and let every set in
the filter `F` contain the preimage under `j` of a neighbourhood of `1` (`hF : nearOne Γ ≤ F`). A
representation `ρ` on `T` is admissible along `F` when the elements of `Bmax ⊗ T` fixed by
`j(g) ⊗ ρ(g)` for `F`-almost all `g` span `Bmax ⊗ T` over `Bmax`. If each `τ i` is admissible along
`F` (`hA`) and finitely many `ℤ_[p]`-linear maps `f i : T' → S i` are jointly injective (`hi`) and
equivariant for `F`-almost all `g` (`hf`), then `ρ'` is admissible along `F`.

A form of Fontaine's stability of admissible representations under finite direct sums and
subrepresentations. -/
lemma IsAdmissible.of_jointly_injective : IsAdmissible ρ' F := by
  obtain ⟨Ψ, hΨ⟩ := exists_leftInverse_baseChange f hi
  refine .of_retraction hF hA (fun i ↦ (f i).baseChange Bmax) (fun i ↦ ?_) Ψ hΨ
  filter_upwards [hf i] with g hg x using (tensorAction_periodTensorMap hg _ x).symm

end

/-- The action of `g` in `G_p` on `Bmax ⊗ T` is the action of the pair `(1, g)` of `FrobGal`. -/
lemma tensorAction_gp_eq_tensorAction_frobGal (g : Gp p) (f : End R T)
    (x : Bmax ⊗[ℤ_[p]] T) :
    tensorAction Bmax g f x = tensorAction Bmax ((1, g) : FrobGal) f x := rfl

section

/-! ### The operators attached to Weil pairs

Here `hs : IsWeilPair (toGp s) m` says that `(toGp s, m)` is a Weil pair: `toGp s` acts on the
residue field of the integers of `Q̄_p` as `x ↦ x ^ (1 / p ^ m)`. -/

attribute [local simp] _root_.GRHReadable.New.Period.linearFrob_apply
/-- Let `ρ` be potentially crystalline and `toGp s` in inertia (`(toGp s, 0)` a Weil pair). On
`Dpcris ρ`, the elements fixed by all `g` near `1`, the map `linearFrob ρ s 0` is the action of
`s`. -/
lemma linearFrob_zero_apply (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (toGp s) 0)
    {d : Bmax ⊗[ℤ_[p]] T} (hd : d ∈ Dpcris ρ) :
    linearFrob ρ s 0 d = tensorAction Bmax (toGp s) (ρ s) d :=
  (linearFrob_apply h hs hd).trans (tensorAction_gp_eq_tensorAction_frobGal ..).symm

end

/-- Let `ρ` be crystalline and let `toGp s` lie in inertia, that is, `(toGp s, 0)` is a Weil pair,
so `toGp s` acts trivially on the residue field of Q̄_p's valuation ring. Then `linearFrob ρ s 0` is
the identity. This is the `Bmax`-linear endomorphism of `Bmax ⊗ T` that agrees with `toGp s ⊗ ρ s`
on `Dpcris ρ`.

This is one direction of Fontaine's criterion that a potentially crystalline representation is
crystalline exactly when inertia acts trivially on its Weil–Deligne representation. -/
lemma IsCrystalline.linearFrob_eq_one (h : IsCrystalline ρ) (hs : IsWeilPair (toGp s) 0) :
    linearFrob ρ s 0 = 1 := by
  refine ext_on h fun d hd ↦ ?_
  have hd_all : ∀ g : Γ, tensorAction Bmax (toGp g) (ρ g) d = d := eventually_top.mp hd
  have hd_near : d ∈ Dpcris ρ := Eventually.of_forall (f := nearOne Γ) hd_all
  rw [linearFrob_zero_apply h.isPotentiallyCrystalline hs hd_near, hd_all, Module.End.one_apply]

variable [AddCommGroup T''] [Module R T''] [Module ℤ_[p] T''] [IsScalarTower ℤ_[p] R T''] (c : ℤ)
  {σ : Representation R Γ T''}
  (v : IsPotentiallyCrystalline σ) (B : (T'' →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] T' : Type))
  (hB_equiv : ∀ (g : Γ) (x : T'') (y : T), B (σ g x) (ρ g y) = ρ' g (B x y))

include hB_equiv

/-- For `B` equivariant (`hB_equiv`), the base change of `B` to `Bmax` sends a pair of elements
fixed along `F` to an element fixed along `F`, for the actions `toGp g ⊗ σ g`, `toGp g ⊗ ρ g`,
`toGp g ⊗ ρ' g` on `Bmax ⊗ T''`, `Bmax ⊗ T`, `Bmax ⊗ T'`. -/
lemma baseChangePairing_mem_fixedPeriods {x : Bmax ⊗[ℤ_[p]] T''} {y : Bmax ⊗[ℤ_[p]] T} :
    x ∈ fixedPeriods σ Bmax F →
    y ∈ fixedPeriods ρ Bmax F →
    baseChangePairing B x y ∈ fixedPeriods ρ' Bmax F := by
  intro hx hy
  filter_upwards [hx, hy] with g x_fix y_fix
  have h_map : baseChangePairing B (tensorAction Bmax (toGp g) (σ g) x)
      (tensorAction Bmax (toGp g) (ρ g) y) =
      tensorAction Bmax (toGp g) (ρ' g) (baseChangePairing B x y) :=
    baseChangePairing_map B (hB_equiv g) x y (smul_mul' (toGp g))
  rw [← h_map, x_fix, y_fix]

/-- Let `B : T'' → T → T'` be a `ℤ_[p]`-bilinear map, equivariant for `σ`, `ρ`, `ρ'` (`hB_equiv`),
whose values span `T'` over `ℤ_[p]` (`h_surj`). If `σ` and `ρ` are admissible along `F` (the
elements of `Bmax ⊗ T''` and `Bmax ⊗ T` fixed along `F` span them over `Bmax`), then so is `ρ'`.

A form of the stability of admissible representations under tensor products and quotients in
Fontaine's formalism. -/
lemma IsAdmissible.of_bilinear (hσ : IsAdmissible σ F) (hρ : IsAdmissible ρ F)
    (h_surj : Surjective (TensorProduct.lift B)) :
    IsAdmissible ρ' F := by
  -- Products of invariants are invariant, so the span of the invariants of `ρ'` contains the
  -- product `1 ⊗ B x y` of `1 ⊗ x` and `1 ⊗ y`, which are both spanned by invariants.
  have h_fixed_pair : ∀ x ∈ fixedPeriods σ Bmax F, ∀ y ∈ fixedPeriods ρ Bmax F,
      baseChangePairing B x y ∈ span Bmax (fixedPeriods ρ' Bmax F) :=
    fun x hx y hy ↦ subset_span (baseChangePairing_mem_fixedPeriods B hB_equiv hx hy)
  have h_pure (x : T'') (y : T) : (1 : Bmax) ⊗ₜ B x y ∈ span Bmax (fixedPeriods ρ' Bmax F) := by
    simpa [baseChangePairing] using BilinMap.apply_apply_mem_of_mem_span _ _ _
      (baseChangePairing B) h_fixed_pair (1 ⊗ₜ x) (1 ⊗ₜ y) (hσ.ge trivial) (hρ.ge trivial)
  refine isAdmissible_of_one_tmul_mem_span (h_surj.forall.mpr fun z ↦ ?_)
  induction z with
  | tmul x y => simpa using h_pure x y
  | add z z' hz hz' => simpa [tmul_add] using add_mem hz hz'

end New.Period

/-!
## Crystalline descent from inertia

`New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: if `ρ` is potentially
crystalline (`New.Period.IsPotentiallyCrystalline`) and `New.Period.linearFrob ρ s 0 = 1` for every
`s` with `toGp s` in inertia, then `ρ` is crystalline (`New.Period.IsCrystalline`).
-/

section CrystallineDescent

open _root_.Submodule _root_.GRHReadable.Subgroup _root_.Subgroup _root_.IsIntegral _root_.Module.End _root_.NonarchimedeanGroup

/-- Descent: let `ρ` be a potentially crystalline representation of `Γ`, where `toGp : Γ → Gp p` has
open image. Suppose that for every `s` with `toGp s` in inertia (`IsWeilPair (toGp s) 0`),
`linearFrob ρ s 0` is the identity; this map is the `Bmax`-linear endomorphism of `Bmax ⊗ T` that
agrees with `toGp s ⊗ ρ s` on `Dpcris ρ`. Then `ρ` is crystalline, i.e. the elements of `Bmax ⊗ T`
fixed by all of `Γ` span it over `Bmax`. The field fixed by inertia and by a small open subgroup is
unramified, so its integers are Witt vectors, which lie in `Bmax`.

A variant of the criterion that a potentially crystalline representation is crystalline when inertia
fixes its D_pcris. -/
lemma New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes {p : ℕ} [ThePrime p]
    {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
    [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p] {ρ : Representation R Γ T}
    (h : IsPotentiallyCrystalline ρ)
    (hI : ∀ s : Γ, IsWeilPair (toGp s) 0 → linearFrob ρ s 0 = 1) :
    IsCrystalline ρ := by
  -- A period `y` fixed near `1` is fixed by the preimage of the open subgroup `U` generated by
  -- inertia and a small open `V`. Galois descent from `U` over the field `L` of algebraic elements
  -- of `Bmax` needs that whatever fixes the `U`-fixed part of `L` lies in `U`: the chart of `U` is
  -- unramified, and its constants lie in that part.
  refine eq_top_mono (span_le.mpr fun y hy ↦ ?_) h
  -- Every element of the open subgroup `V` is `toGp t` for some `t` that fixes `y`.
  obtain ⟨V, hV⟩ := is_nonarchimedean _ (nhds_one_le_map_nearOne Γ (Filter.image_mem_map hy))
  have inertia_normal : (inertiaGroup (Gp p) (intQpBar p)).Normal := by
    refine ⟨fun s hs g ↦ ?_⟩
    have h_conj := hs.conj g
    rwa [isLocalGalois_padic.mem_decompGroup g] at h_conj
  let U : OpenSubgroup (Gp p) :=
    ⟨inertiaGroup (Gp p) (intQpBar p) ⊔ V, isOpen_mono le_sup_right V.isOpen⟩
  have quotient_finite : Finite (Gp p ⧸ U.toSubgroup) := quotient_finite_of_isOpen _ U.isOpen
  -- The chart `c` of `U`: the group `U` fixes its constants `WittFq c.f` and `θ z` (`h_fix`), and
  -- `E = z + p` if `U` contains inertia (`h_unram`).
  obtain ⟨c, h_fix, -, h_unram, -⟩ := Lift.exists_kummerChart U.toSubgroup
    (𝒥 := ⟨U.toSubgroup.subtype, ⟨by simpa using U.isOpen⟩⟩)
  let L : Subalgebra ℚ_[p] Bmax := integralClosure ℚ_[p] Bmax
  let fieldL : Field L := (isField_of_isIntegral_of_isField' (Field.toIsField ℚ_[p])).toField
  refine span_subset_span L _ _
    (mem_span_fixed (A := L) 𝒥.toGp (U := U) (.tprod (actionRep _ Bmax toGp) (overZp ρ))
      (fun g a x ↦ tensorAction_smul ..) (fun g hg ↦ ?_) fun s hs ↦ ?_)
  · -- Write `toGp g = i * toGp t` with `i` in inertia and `toGp t ∈ V`; both `t` and `g / t` fix
    -- `y`.
    obtain ⟨i, hi, v, hv, h_eq⟩ := mem_sup_of_normal_left.mp hg
    obtain ⟨t, ht, rfl⟩ := hV hv
    have h_weil : IsWeilPair (toGp (g / t)) 0 := by simpa [isWeilPair_zero_iff, ← h_eq]
    have h_t : tensorAction Bmax (toGp t) (ρ t) y = y := ht
    -- `g / t` lies in inertia, where `linearFrob ρ (g / t) 0 = 1` by `hI`.
    have h_gt : tensorAction Bmax (toGp (g / t)) (ρ (g / t)) y = y := by
      rw [← linearFrob_zero_apply h h_weil hy, hI _ h_weil, Module.End.one_apply]
    show tensorAction Bmax (toGp g) (ρ g) y = y
    rw [← div_mul_cancel g t, map_mul, map_mul, ← tensorAction_tensorAction, h_t, h_gt]
  -- The constants are integral over `ℤ_[p]` and fixed by `U`, so `s` fixes them.
  have h_const : Lift.FixesLambda c.f s := by
    intro a
    let a' : Ainf := algebraMap (Lift.WittFq c.f) Ainf a
    let b : L := ⟨algebraMap Ainf Bmax a', (of_finite ℤ_[p] a).algebraMap.algebraMap.tower_top⟩
    have hb_fix (u : U.toSubgroup) : u • b = b := by
      have ha' : (u : Gp p) • a' = a' := (h_fix u).left a
      have h_val : (u : Gp p) • algebraMap Ainf Bmax a' = algebraMap Ainf Bmax a' := by
        rw [smul_algebraMap_eq_algebraMap_smul, ha']
      exact Subtype.ext h_val
    have hsb_val : s • algebraMap Ainf Bmax a' = algebraMap Ainf Bmax a' :=
      congrArg Subtype.val (hs ⟨b, hb_fix⟩)
    rw [smul_algebraMap_eq_algebraMap_smul] at hsb_val
    simpa using injective_BPlus_Bmax hsb_val
  -- As `U` contains inertia, `E = z + p`, so `θ z = -p` is fixed by `s`.
  obtain ⟨hE : c.E = c.z + p, -, -⟩ := h_unram (le_sup_left.trans U.toSubgroup.range_subtype.ge)
  have hz : s • theta c.z = theta c.z := by simp [← sub_eq_of_eq_add hE, c.theta_E]
  -- What fixes the constants and `θ z` lies in `U`.
  exact U.toSubgroup.range_subtype.le (c.chart_isChartOf s ⟨h_const, hz⟩)

end CrystallineDescent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.LocalConditions
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local conditions on ℓ-adic Galois representations and their passage to retracts

This file defines local conditions on an `ℓ`-adic representation `r` of `Gal(Ω/E)` (`New.GalRep`) at
a place `A` of `Ω`, that is a `ClosurePlace`: a valuation subring of the fixed field `Ω`, with
valuation `A.valuation`. For `A` above `ℓ`, each condition is stated along the local data
`New.GaloisRep.PadicPlaceEmbedding E A ℓ`. These data consist of an embedding of `Ω` in `ℚ̄_ℓ` that
induces `A`, and a map with open image from the decomposition group to the Galois group of `ℚ_ℓ`.
This map respects Frobenius elements, inertia and the cyclotomic character. Finite type and killing
polynomials pass from a representation to one that embeds in it near the identity. This covers
subrepresentations, restriction to open subgroups and conjugation by automorphisms of `Ω`.

## Main definitions and results

* `New.GaloisRep.IsGoodAt`: unramified, or crystalline.
* `New.GaloisRep.IsFiniteTypeAt`: trivial on an open part of inertia, or potentially crystalline.
* `New.GaloisRep.PolyKillsAt`: the polynomial `P` kills `s`.
* `New.GaloisRep.JumpsRelAt`, `New.GaloisRep.HasJumpsAt`: the Hodge–Tate jumps compared with
  multisets `J`.
* `New.GaloisRep.IsSphericalAbove`: the three conditions that hold at a spherical place `w` of `E`.
* `New.GaloisRep.isFiniteTypeAt_of_retract`, `New.GaloisRep.polyKillsAt_of_retract`,
  `New.GaloisRep.jumpsRelAt_of_retract` (under an extra hypothesis), bundled in
  `New.GaloisRep.local_clauses_of_retract`: finite type, killing polynomials and jumps pass from
  `r'` to a representation `r` that embeds in `r'` near the identity.

Notions from other files:
* `New.Gp`: The absolute Galois group G_p = Gal(Q̄_p over Q_p).
* `New.Period.IsCrystalline`: The elements of B⊗T fixed by the whole group (for
  `New.Period.IsPotentiallyCrystalline`: by the elements near 1) span B⊗T over the period ring B.
* `New.Period.IsWeilPair`: (s, m) with s in G_p acting on the residue field as x ↦ x^(1/p^m).
* `New.Period.IsKilledBy`: T is potentially crystalline and P(β_{s,m}) = 0 on B⊗T, where β_{s,m} is
  the operator `New.Period.linearFrob` of the pair (s, m).
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.inertiaGroup`: the σ with `New.IsFrob A 1 σ`.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` and `Lib.ClassField.Places.LocalFields` for sources.
-/

/-!
## Local conditions at a place

All conditions except those on jumps also have a clause for `A` not above `ℓ` (`A.valuation ℓ = 1`).
-/

namespace New.GaloisRep

open _root_.GRHReadable.New.Period

variable (ℓ : ℕ) [ThePrime ℓ] (E m : Type) [Fintype m] [DecidableEq m] [Field E] [Algebra E Ω]

/-- A homomorphism from Gal(Ω/E) to the invertible matrices over ℚ̄_ℓ with rows and columns
indexed by m; continuity is not part of the definition. -/
abbrev _root_.GRHReadable.New.GalRep : Type := Gal(Ω/E) →* GL m (PadicAlgCl ℓ)

/-- An embedding of Ω in ℚ̄_ℓ that induces the place A, together with a homomorphism with open image
from the decomposition group of A to Gal(ℚ̄_ℓ/ℚ_ℓ) that goes with it (j(g)(e x) = e(g x) for g in
the decomposition group, the valuation ring of ℚ̄_ℓ pulls back along e to A, and j is an open
embedding) in the sense of `New.GaloisRep.InducesPlace`. -/
class PadicPlaceEmbedding (A : ClosurePlace) (ℓ : outParam ℕ) [ThePrime ℓ] extends OverGp
  (decompGroup Gal(Ω/E) A) ℓ where
  /-- The embedding of Ω in ℚ̄_ℓ. -/
  e : Ω →+* PadicAlgCl ℓ
  /-- The embedding induces the place A, and the map of the decomposition group goes with it. -/
  inducesPlace : InducesPlace E A e toGp

variable {ℓ E m} (r : GalRep ℓ E m)
  (A : ClosurePlace) [NumberField E] [PadicIso ℓ]
  (R : ℕ → ℕ → Prop) (J : (E →+* ℂ) → Multiset ℤ) (w : FinPlace E)

/-- The restriction of r to the decomposition group of A, acting on column vectors over ℚ̄_ℓ. -/
noncomputable abbrev decompRep :
    Representation (PadicAlgCl ℓ) (decompGroup Gal(Ω/E) A) (m → PadicAlgCl ℓ) :=
  matrixRep (r.comp (decompGroup Gal(Ω/E) A).subtype)

/-- The representation r is good at the place A of Ω: r is trivial on the inertia group of A if ℓ
is a unit at A, and its restriction to the decomposition group of A is crystalline along every
local datum `New.GaloisRep.PadicPlaceEmbedding E A ℓ` (an embedding in Q̄_ℓ inducing A). -/
def IsGoodAt : Prop :=
  -- when `ℓ` is a unit at `A`: trivial on the inertia group
  (A.valuation ℓ = 1 → ∀ s ∈ inertiaGroup Gal(Ω/E) A, r s = 1) ∧
  -- for every local datum at `A`: crystalline
  ∀ [PadicPlaceEmbedding E A ℓ], IsCrystalline (decompRep r A)

/-- r is trivial on the inertia elements in a neighbourhood of 1 if ℓ is a unit at A, and
potentially crystalline along every embedding in Q̄_ℓ inducing A.

This corresponds to the classical condition that the Weil–Deligne representation of r at A is
defined and has zero monodromy operator (Grothendieck, Fontaine, Berger). -/
def IsFiniteTypeAt : Prop :=
  -- when `ℓ` is a unit at `A`: trivial on the elements of inertia near `1`
  (A.valuation ℓ = 1 → ∀ᶠ s : Gal(Ω/E) in nhds 1, s ∈ inertiaGroup Gal(Ω/E) A → r s = 1) ∧
  -- for every local datum at `A`: potentially crystalline
  ∀ [PadicPlaceEmbedding E A ℓ], IsPotentiallyCrystalline (decompRep r A)

/-- The polynomial P kills the element s of Gal(Ω/E) at the place A for r: P(r(s)) = 0 if ℓ is a
unit at A, and `New.Period.IsKilledBy` holds for every Weil pair (j s, k) with s in the
decomposition group, along every local datum (e, j) at A.

Of the Weil–Deligne representation of r at A (Fontaine's, for A above ℓ), this records only which
polynomials kill a Weil group element; for `A` above `ℓ` the monodromy operator does not enter. -/
def PolyKillsAt (s : Gal(Ω/E)) (P : Polynomial (PadicAlgCl ℓ)) : Prop :=
  (A.valuation ℓ = 1 → Polynomial.aeval (r s : Matrix m m (PadicAlgCl ℓ)) P = 0) ∧
  -- for every local datum at `A`: `IsKilledBy` for every Weil pair `(toGp s, k)`
  ∀ [L : PadicPlaceEmbedding E A ℓ] ⦃hs : s ∈ decompGroup Gal(Ω/E) A⦄ ⦃k : ℕ⦄,
    IsWeilPair (L.toGp ⟨s, hs⟩) k → IsKilledBy (decompRep r A) ⟨s, hs⟩ k P

/-- Comparison of the Hodge–Tate jumps of `r` at `A` with given multisets `J τ`. For each local
datum at `A` with embedding `e`, each `γ` that agrees with an element `g` of `Gal(ℚ̄_ℓ/ℚ_ℓ)`, and
each integer `u`, the relation `R` holds between two multiplicities. The first is the multiplicity
of `u` in `J` at the embedding `ιℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`. The second is the multiplicity of `u`
as a jump of `r` at `γ`. For `R = (· = ·)` the jumps are exactly `J` (`New.GaloisRep.HasJumpsAt`).
For `R = New.GaloisRep.OccursIn` every member of `J` is a jump. The condition holds vacuously if
there is no local datum at `A`. Here `ιℓ : ℂ ≃+* ℚ̄_ℓ` is the isomorphism fixed by `New.PadicIso ℓ`,
and `New.Period.jump` is the dimension of the space of Hodge–Tate maps of weight `u`. -/
def JumpsRelAt : Prop :=
  -- for every local datum at `A`, and for every `γ` induced by an element `g` of `Gp ℓ`
  ∀ ⦃L : PadicPlaceEmbedding E A ℓ⦄ ⦃γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]⦄ ⦃g : Gp ℓ⦄,
    (∀ x : PadicAlgCl ℓ, γ x = ↑(g x)) →
    -- the multiplicity of `u` in `J` at the complex embedding given by `g⁻¹ ∘ e` is related to
    -- its multiplicity as a jump at `γ`
    ∀ u : ℤ, R ((J (RingHom.comp ιℓ.symm
        (RingHom.comp ↑g⁻¹ (L.e.comp (algebraMap E Ω)) : E →+* PadicAlgCl ℓ))).count u)
      (jump (decompRep r A) γ u)

/-- For each local datum at `A` with embedding `e` and each `g` in `Gal(ℚ̄_ℓ/ℚ_ℓ)`, the Hodge–Tate
jumps of `r` at `g`, with multiplicity, are `J` at the embedding `ιℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`. -/
abbrev HasJumpsAt : Prop := JumpsRelAt r A Eq J

/-- At every place A of Ω above the finite place w of E (`New.IsPlaceOver A w`): r is good at A
(`New.GaloisRep.IsGoodAt`), its jump multiplicities are related to J by R, and P kills every
geometric Frobenius s at A, that is every s whose inverse is an arithmetic Frobenius for the
residue field size `w.q` of w. -/
def IsSphericalAbove (P : Polynomial (PadicAlgCl ℓ)) : Prop :=
  ∀ ⦃A : ClosurePlace⦄, IsPlaceOver A w →
    -- (a) unramified or crystalline
    IsGoodAt r A ∧
    -- (b) the jumps are related to `J` by `R`
    JumpsRelAt r A R J ∧
    -- (c) `P` kills every geometric Frobenius element
    ∀ s : Gal(Ω/E), IsFrob A w.q s⁻¹ → PolyKillsAt r A s P

end New.GaloisRep

/-!
## Local embeddings and Frobenii, inertia and the cyclotomic character

Take the data `New.GaloisRep.PadicPlaceEmbedding E A ℓ`. The map of the decomposition group of `A`
into Gal(ℚ̄_ℓ over ℚ_ℓ) respects Frobenius elements
(`New.GaloisRep.PadicPlaceEmbedding.isFrob_iff`). It respects inertia
(`New.GaloisRep.PadicPlaceEmbedding.isWeilPair_zero_iff`). It respects the cyclotomic character
(`New.GaloisRep.PadicPlaceEmbedding.cyclotomicGp_eq_cyclotomicChar`).
-/

namespace New.GaloisRep.PadicPlaceEmbedding

variable {ℓ : ℕ} [ThePrime ℓ]
  {E : Type} [Field E] [Algebra E Ω]
  {A : ClosurePlace} [h : PadicPlaceEmbedding E A ℓ]

/-- Let the local datum h at A consist of the embedding e of Ω in ℚ̄_ℓ and the map j = `h.toGp` of
decomposition groups. Then s in the decomposition group of A is an arithmetic q-Frobenius at A
exactly when j(s) is one for the valuation ring of ℚ̄_ℓ. -/
lemma isFrob_iff {q : ℕ} {s : decompGroup Gal(Ω/E) A} :
    IsFrob (intQpBar ℓ) q (h.toGp s) ↔ IsFrob A q s.val := by
  -- Taking the datum apart replaces `A` by `(intQpBar ℓ).comap e`.
  obtain @⟨_, e, ⟨rfl, h_equivariant⟩, -⟩ := h
  -- The Frobenius congruence is a closed condition on `x`: the integers are open and the open
  -- unit ball is closed. So it passes from the dense image of `e` to all of `PadicAlgCl ℓ`.
  let g : Gp ℓ := Period.OverGp.toGp s
  have h_closed : IsClosed {x : PadicAlgCl ℓ | ‖x‖₊ ≤ 1 → g • x - x ^ q ∈ Metric.ball 0 1} :=
    isClosed_imp (Valued.isOpen_integer (PadicAlgCl ℓ))
      ((IsUltrametricDist.isClosed_ball (0 : PadicAlgCl ℓ) 1).preimage (by fun_prop))
  -- Both valuations are read off from the norm of `PadicAlgCl ℓ`; `Metric.mem_ball` stays folded,
  -- as the closedness argument above is stated with the open unit ball.
  calc IsFrob (intQpBar ℓ) q g
      ↔ ∀ x : PadicAlgCl ℓ, ‖x‖₊ ≤ 1 → g • x - x ^ q ∈ Metric.ball 0 1 := by
        simp [IsFrob, isLocalGalois_padic.mem_decompGroup, ← mem_ball_zero_iff, -Metric.mem_ball]
    _ ↔ ∀ x : Ω, ‖e x‖₊ ≤ 1 → g (e x) - e x ^ q ∈ Metric.ball 0 1 :=
        ⟨fun h_all x ↦ h_all (e x), isClosed_property (denseRange_emb_padicAlgCl e) h_closed⟩
    _ ↔ IsFrob ((intQpBar ℓ).comap e) q s.val := by
        simp [g, IsFrob, comap_apply_lt_one_iff, ← h_equivariant, ← mem_ball_zero_iff,
          -Metric.mem_ball,
          -AlgEquiv.smul_def]

/-- Let j = `h.toGp` be the map of decomposition groups of the local datum h at A. For s in the
decomposition group of A, (j s, 0) is a Weil pair, that is j s lies in the inertia group of ℚ̄_ℓ,
exactly when s lies in the inertia group of A. -/
lemma isWeilPair_zero_iff {s : decompGroup Gal(Ω/E) A} :
    Period.IsWeilPair (h.toGp s) 0 ↔ ↑s ∈ inertiaGroup (decompGroup Gal(Ω/E) A) A :=
  -- Both inertia groups consist of the Frobenius elements for `q = 1`.
  Period.isWeilPair_zero_iff.trans isFrob_iff

end New.GaloisRep.PadicPlaceEmbedding

/-!
## Passage of local conditions to retracts and open embeddings

`New.GaloisRep.isFiniteTypeAt_of_retract`, `New.GaloisRep.jumpsRelAt_of_retract` and
`New.GaloisRep.polyKillsAt_of_retract` move local conditions from a Galois representation `r'` to a
representation `r` that embeds in it near the identity (for jumps, isomorphically near the
identity), possibly over another number field. They also cover isomorphic representations.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.NeighbourLattices
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_betaK _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Neighbours of the standard lattice

Let E be a CM field with Weil data (`WeilData E`, used here for a primitive 5040th root of unity,
hence √-1, and an element of trace 1), so that every finite place of its real subfield is split or
inert; let L = Ô^n be the standard lattice (`New.stdLattice`) with the form ⟨x, z⟩ = x* z, and w a
finite place of E with uniformiser ϖ and residue field k_w of order q_w. A vector x that is
supported at w, lies outside L, and has ϖx ∈ L and ⟨x, x⟩ integral defines a neighbour L₁ = L₀ + Ôx
of L, where L₀ = {z ∈ L : ⟨x, z⟩ integral}. A quasi-reflection ρ supported on w and its conjugate
maps L₁ into L. The same ρ serves all x with the same line of ϖx in k_w^n and the same residue of
ϖ⟨b, cx − b⟩, where b is a fixed such vector with this line and c a unit with cx − b ∈ L; these
residues number at most √q_w, and at most one if w is split. A lattice γL ≠ L, for γ unitary, holds
such a vector x at some place w, and passing from γ to ργ divides the index [L : L ∩ γ⁻¹L] = [γL : L
∩ γL] by at least q_w. So a step from L to L₁ towards γL is read as a step from γL to ργL towards L.
This file treats one step; the steps are summed in `Lib.SiegelWeil.UnramifiedSeries.RallisSeries`.

If w is split, L₁ is L enlarged by a line at w and cut down to a hyperplane at w̄. So the steps at w
and at w̄ go up by a line and down by a hyperplane at w. If w is inert, the line of ϖx determines L₀
and its dual L + Ôx, and the residues index the isotropic lines other than L/L₀ in the hermitian
plane (L + Ôx)/L₀.

## Main definitions and results

* `New.SiegelWeil.IsNeighbourVector`, `New.SiegelWeil.MapsNeighbour`: the vector x, and the relation
  ρL₁ ⊆ L.
* `New.SiegelWeil.neighbourResidues`: the residue classes that tell apart the neighbours with the
  same line; `New.SiegelWeil.card_neighbourResidues_le_one` and
  `New.SiegelWeil.card_neighbourResidues_sq_le` bound their number.
* `New.SiegelWeil.exists_family_mapsNeighbour`: a family of ρ, indexed by lines and residue classes,
  serves all x.
* `New.SiegelWeil.exists_isNeighbourVector_mulVec`: a lattice γL ≠ L holds such a vector.
* `New.SiegelWeil.q_mul_norm_finMultiplier_mul_sq_le`: one step lowers the index.

Notions from other files:
* `New.stdLattice E n`: the standard lattice Ô^n, where `Ô E` is the ring of integral finite adeles
  in the finite adele ring `𝔸f E`; `singleAdele w a` is the finite adele with component a at w and 0
  elsewhere, so `singleAdele w c • x` is the multiple c x at w.
* `New.finMultiplier γ`: its squared absolute value is the index [L : L ∩ γ⁻¹L].

## Relation to the literature

Known result: Kneser's neighbours. Here only the standard lattice over the integral finite adeles
and its translates by unitary elements are treated; split and inert places are treated by the same
step, taken at w or at its conjugate. Source: M. Greenberg, J. Voight, Lattice methods for algebraic
modular forms on classical groups (2014), section 5.
-/

namespace New.SiegelWeil

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.IsLocalRing

section NeighbourVector

variable {E n : Type*} [Field E] [NumberField E] {w : FinPlace E}

/-! ### Integral finite adeles and products at one place -/

/-- A finite adele that vanishes away from `w` and is integral at `w` is integral. -/
lemma mem_Ô_of_eq_zero_of_ne {s : 𝔸f E} (h_supp : ∀ u : FinPlace E, u ≠ w → s u = 0)
    (h_le : v (s w) ≤ 1) : s ∈ Ô E := by
  refine mem_Ô.2 fun u ↦ ?_
  rcases eq_or_ne u w with rfl | hu <;> simp [*]

lemma singleAdele_mem_Ô {a : LocField w} (ha : v a ≤ 1) : singleAdele w a ∈ Ô E :=
  mem_Ô_of_eq_zero_of_ne (fun _ hu ↦ singleAdele_of_ne hu a) (by rwa [singleAdele_same])

/-- Multiplication by the idempotent at `w` keeps the component at `w` and deletes the others. -/
lemma singleAdele_one_mul (s : 𝔸f E) : singleAdele w 1 * s = singleAdele w (s w) := by
  ext1 u
  rcases eq_or_ne u w with rfl | hu <;> simp [singleAdele_of_ne, *]

/-- The standard lattice contains the vectors with one integral coordinate and all others zero. -/
lemma single_mem_stdLattice [Fintype n] [DecidableEq n] {a : 𝔸f E} (ha : a ∈ Ô E) (k : n) :
    Pi.single k a ∈ stdLattice E n := by
  intro j
  rcases eq_or_ne j k with rfl | hj <;> simp [*]

/-- The component at `u` of the adelic product `x* z = ∑ j, x̄ j * z j`, computed in the local field
at `u`. -/
lemma star_dotProduct_apply [IsCMField E] [Fintype n] (x z : n → 𝔸f E) (u : FinPlace E) :
    (star x ⬝ᵥ z) u = ∑ j : n, star (x j) u * z j u :=
  map_sum (evalAt u) (fun j : n ↦ star (x j) * z j) Finset.univ

/-! ### Neighbour vectors and their residues -/

/-- The vector `x` defines a neighbour at `w` of the standard lattice `L`: it is supported at
`w`, `ϖ x ∈ L` and `x ∉ L` for a uniformiser `ϖ` at `w`, and its norm `x* x` is integral. -/
structure IsNeighbourVector [IsCMField E] [Fintype n] (w : FinPlace E) (x : n → 𝔸f E) : Prop where
  /-- The components away from `w` vanish. -/
  eq_zero_of_ne (j : n) : ∀ u : FinPlace E, u ≠ w → x j u = 0
  /-- The coordinates have poles of order at most one at `w`. -/
  v_le (j : n) : v (x j w) ≤ exp 1
  /-- Some coordinate has a pole at `w`. -/
  exists_v_eq : ∃ k : n, v (x k w) = exp 1
  /-- The norm is integral. -/
  norm_mem : star x ⬝ᵥ x ∈ Ô E

/-- The unitary element `ρ` maps the neighbour `L₀ + Ô x` into the standard lattice `L`, where
`L₀` is the lattice of the `z ∈ L` with `x* z` integral. -/
structure MapsNeighbour [IsCMField E] [Fintype n] [DecidableEq n] (ρ : Gf E n) (x : n → 𝔸f E) :
    Prop where
  /-- `ρ` maps `L₀` into `L`. -/
  mulVec_mem_of_dot_mem :
    ∀ z ∈ stdLattice E n, star x ⬝ᵥ z ∈ Ô E → ρ.val.val *ᵥ z ∈ stdLattice E n
  /-- `ρ` maps `x` into `L`. -/
  mulVec_mem : ρ.val.val *ᵥ x ∈ stdLattice E n

/-- The residue class of `ϖ s` at `w`, for the chosen uniformiser `ϖ` (and `0` if `ϖ s` is not
integral). -/
noncomputable def polarResidue (s : LocField w) : ResField w :=
  residueOrZero ((uniformizer w).val * s)

/-- The residue classes of `ϖ s` for the finite adeles `s` that are supported at `w`, have a pole
of order at most one and have integral trace `s + s̄`. They tell apart the neighbours that belong
to the same line: for `w` inert, a neighbour vector `b` and `a ∈ L`, the norm of `b + a` is integral
exactly when `s = b* a` has integral trace. -/
def neighbourResidues [IsCMField E] (w : FinPlace E) : Set (ResField w) :=
  {r : ResField w | ∃ s : 𝔸f E, (∀ u : FinPlace E, u ≠ w → s u = 0) ∧ v (s w) ≤ exp 1 ∧
    s + star s ∈ Ô E ∧ r = polarResidue (s w)}

lemma uniformizer_mul_mem {s : LocField w} (hs : v s ≤ exp 1) :
    (uniformizer w).val * s ∈ LocInt w := by
  rwa [mem_LocInt, map_mul, v_uniformizer, WithZero.exp_neg, inv_mul_le_one₀ exp_pos]

/-- If `s` has a pole of order at most one, its polar residue is the residue of the local integer
`ϖ s`. -/
lemma polarResidue_eq_residue {s : LocField w} (hs : v s ≤ exp 1) :
    polarResidue s = residue (LocInt w) ⟨(uniformizer w).val * s, uniformizer_mul_mem hs⟩ :=
  residueOrZero_coe (⟨(uniformizer w).val * s, uniformizer_mul_mem hs⟩ : LocInt w)

/-- An element with a pole of order at most one is integral if and only if its polar residue, the
residue class of `ϖ s`, vanishes. -/
lemma polarResidue_eq_zero_iff {s : LocField w} (hs : v s ≤ exp 1) :
    polarResidue s = 0 ↔ v s ≤ 1 := by
  rw [polarResidue, residueOrZero_eq_zero, map_mul, v_uniformizer, WithZero.exp_neg, Ne,
    inv_mul_eq_one₀ exp_ne_zero]
  refine ⟨fun h_ne ↦ ?_, fun h_le ↦ (h_le.trans_lt (by decide : (1 : ℤᵐ⁰) < exp 1)).ne'⟩
  have h_lt : v s < 1 * exp 1 := by simpa using hs.lt_of_ne' h_ne
  exact (lt_mul_exp_iff_le one_ne_zero).1 h_lt

/-- If `s` and `s'` have poles of order at most one, so does `s + c s'` for a local integer `c`. -/
lemma v_add_mul_le {s s' : LocField w} (hs : v s ≤ exp 1) (hs' : v s' ≤ exp 1) (c : LocInt w) :
    v (s + c * s') ≤ exp 1 :=
  v.map_add_le hs (by simpa using mul_le_mul' (mem_LocInt.1 c.prop) hs')

/-- The residue of a local integer vanishes if and only if it is not a unit. -/
lemma residue_eq_zero_iff_v_ne_one (a : LocInt w) :
    residue (LocInt w) a = 0 ↔ v (a : LocField w) ≠ 1 := by
  rw [← residueOrZero_coe, residueOrZero_eq_zero]

/-- On elements with a pole of order at most one, the polar residue is linear over the local
integers. -/
lemma polarResidue_add_mul {s s' : LocField w} (hs : v s ≤ exp 1) (hs' : v s' ≤ exp 1)
    (c : LocInt w) : polarResidue (s + (c : LocField w) * s') =
      polarResidue s + residue (LocInt w) c * polarResidue s' := by
  rw [polarResidue_eq_residue hs, polarResidue_eq_residue hs',
    polarResidue_eq_residue (v_add_mul_le hs hs' c), ← map_mul, ← map_add]
  exact congrArg _ (Subtype.ext (by simp [mul_add, mul_left_comm]))

/-- For `s`, `s'` with poles of order at most one, the polar residue of `s` is `c` times that of
`s'` if and only if `s - c s'` is integral. -/
lemma polarResidue_eq_mul_iff {s s' : LocField w} (hs : v s ≤ exp 1) (hs' : v s' ≤ exp 1)
    (c : LocInt w) :
    polarResidue s = residue (LocInt w) c * polarResidue s' ↔ v (s - c * s') ≤ 1 := by
  have h_sub : s - c * s' = s + (-c : LocInt w) * s' := by simp [sub_eq_add_neg]
  rw [h_sub, ← polarResidue_eq_zero_iff (v_add_mul_le hs hs' (-c)), polarResidue_add_mul hs hs',
    map_neg, neg_mul, add_neg_eq_zero]

/-- Two elements with poles of order at most one have the same polar residue if and only if their
difference is integral. -/
lemma polarResidue_eq_iff {s s' : LocField w} (hs : v s ≤ exp 1) (hs' : v s' ≤ exp 1) :
    polarResidue s = polarResidue s' ↔ v (s - s') ≤ 1 := by
  simpa using polarResidue_eq_mul_iff hs hs' 1

variable [IsCMField E]

/-- At a split place `w` (one that differs from its conjugate) there is at most one class in
`neighbourResidues w`, namely `0`: an integral trace `s + s̄` of an adele supported at `w` makes
`s` integral. -/
lemma card_neighbourResidues_le_one (hw : w.IsSplit) : Nat.card (neighbourResidues w) ≤ 1 := by
  have h_zero : ∀ r ∈ neighbourResidues w, r = 0 := by
    rintro _ ⟨s, h_supp, h_le, h_trace, rfl⟩
    -- As `w` is split, `star w ≠ w`, so `s̄` vanishes at `w`.
    have h_int : v (s w) ≤ 1 := by simpa [h_supp (star w) hw] using mem_Ô.1 h_trace w
    exact (polarResidue_eq_zero_iff h_le).2 h_int
  exact Finite.card_le_one_iff_subsingleton.2 (Set.subsingleton_of_forall_eq 0 h_zero).coe_sort

/-- If `y` is integral, `y - ȳ` has an integral inverse `d`, and `s + y t` and the traces of `s` and
`t` are integral, then `t` is integral. -/
lemma mem_Ô_of_add_mul_mem {d y s t : 𝔸f E} (hd : d ∈ Ô E) (hy : y ∈ Ô E)
    (h_inv : d * (y - star y) = 1) (hs : s + star s ∈ Ô E) (ht : t + star t ∈ Ô E)
    (h_mem : s + y * t ∈ Ô E) : t ∈ Ô E := by
  have h_eq : t = d * (s + y * t + star (s + y * t) - (s + star s) - star y * (t + star t)) := by
    simp only [star_add, star_mul]
    linear_combination -t * h_inv
  rw [h_eq]
  exact mul_mem hd (sub_mem (sub_mem (add_mem h_mem (star_mem_Ô h_mem)) hs)
    (mul_mem (star_mem_Ô hy) ht))

/-- Let `y` be integral with `y - ȳ` inverted by an integral `d`, and let `s`, `s'`, `t`, `t'`
be supported at `w`, with poles of order at most one and integral traces. If `s + y t` and
`s' + y t'` have the same polar residue at `w` (residue of `ϖ` times the component at `w`), then so
do `t` and `t'`. -/
lemma polarResidue_eq_of_add_mul_eq {d y s s' t t' : 𝔸f E} (hd : d ∈ Ô E) (hy : y ∈ Ô E)
    (h_inv : d * (y - star y) = 1) (hs_supp : ∀ u : FinPlace E, u ≠ w → s u = 0)
    (hs'_supp : ∀ u : FinPlace E, u ≠ w → s' u = 0) (ht_supp : ∀ u : FinPlace E, u ≠ w → t u = 0)
    (ht'_supp : ∀ u : FinPlace E, u ≠ w → t' u = 0) (hs_le : v (s w) ≤ exp 1)
    (hs'_le : v (s' w) ≤ exp 1) (ht_le : v (t w) ≤ exp 1) (ht'_le : v (t' w) ≤ exp 1)
    (hs_trace : s + star s ∈ Ô E) (hs'_trace : s' + star s' ∈ Ô E)
    (ht_trace : t + star t ∈ Ô E) (ht'_trace : t' + star t' ∈ Ô E)
    (h_res : polarResidue (s w + y w * t w) = polarResidue (s' w + y w * t' w)) :
    polarResidue (t w) = polarResidue (t' w) := by
  let Y : LocInt w := ⟨y w, mem_Ô.1 hy w⟩
  have h_int : v (s w + y w * t w - (s' w + y w * t' w)) ≤ 1 :=
    (polarResidue_eq_iff (v_add_mul_le hs_le ht_le Y) (v_add_mul_le hs'_le ht'_le Y)).1 h_res
  have h_mem : s - s' + y * (t - t') ∈ Ô E := mem_Ô_of_eq_zero_of_ne (w := w)
    (fun u hu ↦ by simp [hs_supp, hs'_supp, ht_supp, ht'_supp, hu])
    (by simpa [mul_sub, add_sub_add_comm] using h_int)
  have ht_sub : t - t' ∈ Ô E := mem_Ô_of_add_mul_mem hd hy h_inv
    (by simpa [add_sub_add_comm] using sub_mem hs_trace hs'_trace)
    (by simpa [add_sub_add_comm] using sub_mem ht_trace ht'_trace) h_mem
  exact (polarResidue_eq_iff ht_le ht'_le).2 (mem_Ô.1 ht_sub w)

/-- Let `E` contain a primitive 5040th root of unity (`HasPrimitiveRoot5040`). Then the number of
classes in `neighbourResidues w` (the residues of `ϖ s` for `s` supported at `w` with a pole of
order at most one and integral trace) is at most the square root of the order `q_w` of the residue
field at `w`. -/
lemma card_neighbourResidues_sq_le [HasPrimitiveRoot5040 E] :
    Nat.card (neighbourResidues w) ^ 2 ≤ w.q := by
  -- For an integer `y` with `y - ȳ` a unit, the map `(r, r') ↦ r + y r'` is injective on pairs of
  -- classes in `neighbourResidues w`.
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 E, IsUnit (y - star y) := HasPrimitiveRoot5040.exists_isUnit_sub_star
  obtain ⟨d, hd⟩ := hy.exists_left_inv
  let ι (a : 𝓞 E) : 𝔸f E := algebraMap E (𝔸f E) a
  have h_int (a : 𝓞 E) : ι a ∈ Ô E := algebraMap_mem_Ô.2 a.prop
  have h_inv : ι d * (ι y - star (ι y)) = 1 := by simpa [ι] using congrArg ι hd
  let Y : LocInt w := ⟨ι y w, mem_Ô.1 (h_int y) w⟩
  have h_lift (r : neighbourResidues w) : ∃ s : 𝔸f E, (∀ u : FinPlace E, u ≠ w → s u = 0) ∧
      v (s w) ≤ exp 1 ∧ s + star s ∈ Ô E ∧ r = polarResidue (s w) := r.prop
  choose s hs_supp hs_le hs_trace hs_res using h_lift
  rw [sq, ← Nat.card_prod, ← card_ResField]
  refine Nat.card_le_card_of_injective (fun p : neighbourResidues w × neighbourResidues w ↦
    (p.1 : ResField w) + residue (LocInt w) Y * (p.2 : ResField w)) ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩ h_eq
  have h_res : polarResidue (s a w + (Y : LocField w) * s b w) =
      polarResidue (s a' w + (Y : LocField w) * s b' w) := by
    simpa only [polarResidue_add_mul (hs_le _) (hs_le _), ← hs_res] using h_eq
  have hb : (b : ResField w) = b' := by
    rw [hs_res b, hs_res b']
    exact polarResidue_eq_of_add_mul_eq (h_int d) (h_int y) h_inv (hs_supp a) (hs_supp a')
      (hs_supp b) (hs_supp b') (hs_le a) (hs_le a') (hs_le b) (hs_le b') (hs_trace a)
      (hs_trace a') (hs_trace b) (hs_trace b') h_res
  have ha : (a : ResField w) = a' := by simpa [hb] using h_eq
  exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)

/-! ### The line of a neighbour vector -/

variable [Fintype n] {x b : n → 𝔸f E}

/-- The reduction of `ϖ x` modulo `w`, whose coordinates are the polar residues of those of `x`,
is not zero, for a neighbour vector `x`. -/
lemma IsNeighbourVector.polarResidue_ne_zero (hx : IsNeighbourVector w x) :
    (fun j : n ↦ polarResidue (x j w)) ≠ 0 := by
  obtain ⟨k, hk⟩ := hx.exists_v_eq
  refine Function.ne_iff.2 ⟨k, ?_⟩
  simp [polarResidue_eq_zero_iff (hx.v_le k), hk, ← exp_zero]

/-- The line spanned by the reduction of `ϖ x` modulo `w`, for a neighbour vector `x`. -/
noncomputable def IsNeighbourVector.line (hx : IsNeighbourVector w x) :
    Projectivization (ResField w) (n → ResField w) :=
  Projectivization.mk (ResField w) (fun j : n ↦ polarResidue (x j w)) hx.polarResidue_ne_zero

/-- A multiple of a neighbour vector by a local unit is a neighbour vector. -/
lemma IsNeighbourVector.smul (hx : IsNeighbourVector w x) {c : LocField w} (hc : v c = 1) :
    IsNeighbourVector w (singleAdele w c • x) where
  eq_zero_of_ne j u hu := by simp [hx.eq_zero_of_ne j u hu]
  v_le j := by simpa [hc] using hx.v_le j
  exists_v_eq := by simpa [hc] using hx.exists_v_eq
  norm_mem := by
    have hc_mem : singleAdele w c ∈ Ô E := singleAdele_mem_Ô hc.le
    simpa using mul_mem hc_mem (mul_mem (star_mem_Ô hc_mem) hx.norm_mem)

/-- Two neighbour vectors with the same line differ, after scaling by a local unit, by a vector of
the standard lattice. -/
lemma IsNeighbourVector.exists_smul_sub_mem (hb : IsNeighbourVector w b)
    (hx : IsNeighbourVector w x) (h_line : hb.line = hx.line) :
    ∃ c : LocField w, v c = 1 ∧ singleAdele w c • x - b ∈ stdLattice E n := by
  obtain ⟨a, ha⟩ : ∃ a : (ResField w)ˣ,
      a • (fun j : n ↦ polarResidue (x j w)) = fun j : n ↦ polarResidue (b j w) :=
    (Projectivization.mk_eq_mk_iff ..).1 h_line
  obtain ⟨c, hc⟩ : ∃ c : LocInt w, residue (LocInt w) c = a := residue_surjective _
  have hc_val : v (c : LocField w) = 1 :=
    by_contra fun h_ne ↦ hc.trans_ne a.ne_zero ((residue_eq_zero_iff_v_ne_one c).2 h_ne)
  refine ⟨c, hc_val, fun j ↦ mem_Ô_of_eq_zero_of_ne (w := w)
    (fun u hu ↦ by simp [hx.eq_zero_of_ne j u hu, hb.eq_zero_of_ne j u hu]) ?_⟩
  have h_res : polarResidue (b j w) = residue (LocInt w) c * polarResidue (x j w) := by
    simpa [hc, Units.smul_def] using (congrFun ha j).symm
  simpa [Valuation.map_sub_swap v (b j w)] using
    (polarResidue_eq_mul_iff (hb.v_le j) (hx.v_le j) c).1 h_res

/-- For neighbour vectors `b` and `x` at `w`, the product `⟨b, x - b⟩` vanishes away from `w`. -/
lemma IsNeighbourVector.star_dotProduct_sub_eq_zero_of_ne (hb : IsNeighbourVector w b)
    (hx : IsNeighbourVector w x) (u : FinPlace E) (hu : u ≠ w) : (star b ⬝ᵥ (x - b)) u = 0 := by
  simp [star_dotProduct_apply, hx.eq_zero_of_ne _ u hu, hb.eq_zero_of_ne _ u hu]

/-- For a neighbour vector `b` at `w` and a vector `z` of the standard lattice, the product
`b* z = star b ⬝ᵥ z` has a pole of order at most one at `w`. -/
lemma IsNeighbourVector.v_star_dotProduct_le (hb : IsNeighbourVector w b) {z : n → 𝔸f E}
    (hz : z ∈ stdLattice E n) : v ((star b ⬝ᵥ z) w) ≤ exp 1 := by
  rw [star_dotProduct_apply]
  refine v.map_sum_le fun j _ ↦ ?_
  grw [map_mul, v_star_apply, mem_Ô.1 (hz j) w, mul_one]
  rcases eq_or_ne (star w) w with hw | hw
  · rw [hw]
    exact hb.v_le j
  · simp [hb.eq_zero_of_ne j _ hw]

/-- If `a x` and `a' x` are congruent modulo the standard lattice, for a neighbour vector `x` and
local integers `a` and `a'`, then `a` and `a'` have the same residue. -/
lemma IsNeighbourVector.residue_eq_of_smul_mem (hx : IsNeighbourVector w x) {a a' : LocInt w}
    (h_mem : (-singleAdele w (a : LocField w) + singleAdele w (a' : LocField w)) • x ∈
      stdLattice E n) : residue (LocInt w) a = residue (LocInt w) a' := by
  obtain ⟨k, hk⟩ := hx.exists_v_eq
  set d : LocInt w := -a + a' with hd
  have h_le : v (d : LocField w) * exp 1 ≤ 1 := by simpa [hk, hd] using mem_Ô.1 (h_mem k) w
  have h_ne : v (d : LocField w) ≠ 1 := fun h_one ↦ by simp +decide [h_one] at h_le
  simpa [hd, neg_add_eq_zero] using (residue_eq_zero_iff_v_ne_one d).2 h_ne

/-! ### A quasi-reflection maps the neighbour into the standard lattice -/

/-- Let the coordinate `x k` of a neighbour vector have a pole at `w`, and let `t` be integral and,
away from `w`, inverse to an integral `t'`. Then `x k + t` has an integral inverse `c`, and `c x`
lies in the standard lattice. -/
lemma IsNeighbourVector.exists_mul_add_eq_one (hx : IsNeighbourVector w x) {k : n}
    (hk : v (x k w) = exp 1) {t t' : 𝔸f E} (ht : t ∈ Ô E) (ht' : t' ∈ Ô E)
    (h_inv : ∀ u : FinPlace E, u ≠ w → t' u * t u = 1) :
    ∃ c ∈ Ô E, c * (x k + t) = 1 ∧ c • x ∈ stdLattice E n := by
  have h_lt : v (t w) < v (x k w) := ((mem_Ô.1 ht w).trans_lt (by decide)).trans_eq hk.symm
  have h_val : v (x k w + t w) = exp 1 := (v.map_add_eq_of_lt_left h_lt).trans hk
  have h_ne : x k w + t w ≠ 0 := v.ne_zero_iff.1 (h_val.trans_ne exp_ne_zero)
  have h_inv_le : v (x k w + t w)⁻¹ ≤ 1 := by simp +decide [h_val]
  -- The inverse is `1 / (x k + t)` at `w` and `t'` at the other places.
  set c : 𝔸f E := singleAdele w (x k w + t w)⁻¹ + (1 - singleAdele w 1) * t' with hc
  have hc_apply : c w = (x k w + t w)⁻¹ := by simp [hc]
  have hc_mem : c ∈ Ô E := add_mem (singleAdele_mem_Ô h_inv_le)
    (mul_mem (sub_mem (one_mem _) (singleAdele_mem_Ô (by simp))) ht')
  refine ⟨c, hc_mem, ?_, fun j ↦ mem_Ô_of_eq_zero_of_ne (w := w)
    (fun u hu ↦ by simp [hx.eq_zero_of_ne j u hu]) ?_⟩
  · ext1 u
    rcases eq_or_ne u w with rfl | hu
    · simp [hc_apply, h_ne]
    · simpa [hc, singleAdele_of_ne hu, hx.eq_zero_of_ne k u hu] using h_inv u hu
  · have h_le : v ((x k w + t w)⁻¹ * x j w) ≤ 1 := by
      rw [map_mul, map_inv₀, h_val, inv_mul_le_one₀ exp_pos]
      exact hx.v_le j
    simpa [hc_apply] using h_le

end NeighbourVector

section Reflection

section

variable {E n : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]

/-- Let `u` be a vector that vanishes away from a set `S` of places and its conjugate, and let `c`
satisfy `c + c̄ = c̄ c ⟨u, u⟩`. Then the quasi-reflection `z ↦ z - c ⟨u, z⟩ u` is a unitary element
`ρ` supported on `S` and its conjugate, that is, its components at all other places are `1`. -/
lemma exists_quasiReflection {S : Set (FinPlace E)} {u : n → 𝔸f E} {c : 𝔸f E}
    (h_supp : ∀ a : FinPlace E, a ∉ S → star a ∉ S → ∀ i : n, u i a = 0)
    (h_trace : c + star c = star c * c * (star u ⬝ᵥ u)) :
    ∃ ρ ∈ Gf.supportedOn n S,
      ∀ z : n → 𝔸f E, (ρ : Matrix n n (𝔸f E)) *ᵥ z = z - (c * (star u ⬝ᵥ z)) • u := by
  -- The matrix `R = 1 - c P` with `P = u u*` is unitary for the standard form (whose matrix is
  -- `1`), as `P² = ⟨u, u⟩ P`.
  set P : Matrix n n (𝔸f E) := vecMulVec u (star u) with hP
  have hP_star : Pᴴ = P := by rw [hP, conjTranspose_vecMulVec, star_star]
  have hP_sq : P * P = (star u ⬝ᵥ u) • P := by simp [hP, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have h_unitary : (1 - c • P)ᴴ * 1 * (1 - c • P) = 1 := calc
    (1 - c • P)ᴴ * 1 * (1 - c • P) = 1 - (c + star c) • P + (star c * c) • (P * P) := by
      simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hP_star, mul_one,
        sub_mul, mul_sub, one_mul, smul_mul_smul_comm, add_smul]
      abel
    _ = 1 := by rw [hP_sq, smul_smul, ← h_trace, sub_add_cancel]
  refine ⟨U.of isUnit_one _ h_unitary,
    Gf.mem_supportedOn.2 fun a ha ha' ↦ Units.ext (Matrix.ext fun i j ↦ ?_), fun z ↦ ?_⟩
  · change (1 - c • P) i j a = (1 : Matrix n n (LocField a)) i j
    rcases eq_or_ne i j with rfl | hij <;> simp [vecMulVec_apply, h_supp a ha ha', *]
  · change (1 - c • P) *ᵥ z = _
    rw [hP, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

end

variable {E n : Type*} [Field E] [CMType E] {w : FinPlace E} [Fintype n] {x b : n → 𝔸f E}
  [DecidableEq n] {ρ γ : Gf E n}

/-- An integral, self-conjugate finite adele `N` supported at `w` is the trace of an integral `t`
that has an integral inverse away from `w`. The Weil data (instance `WeilData E`) supply the
primitive 5040th root of unity, hence `√-1`, and an element of trace `1`. -/
lemma exists_add_star_eq [WeilData E] {N : 𝔸f E} (hN : N ∈ Ô E) (h_star : star N = N)
    (h_supp : ∀ u : FinPlace E, u ≠ w → N u = 0) :
    ∃ t ∈ Ô E, t + star t = N ∧ ∃ t' ∈ Ô E, ∀ u : FinPlace E, u ≠ w → t' u * t u = 1 := by
  -- Take `t = c₀ N + i`, where `c₀` has trace `1`, `i² = -1` and `ī = -i`.
  obtain ⟨i, hi_sq, hi_star⟩ : ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one
  set I : 𝔸f E := algebraMap E (𝔸f E) i with hI
  have hI_mem : I ∈ Ô E := algebraMap_mem_Ô.2 i.prop
  have hI_sq : -I * I = 1 := by
    simpa [hI] using congrArg (fun a : 𝓞 E ↦ -algebraMap E (𝔸f E) a) hi_sq
  have hI_star : star I = -I := by
    simpa [hI] using congrArg (fun a : 𝓞 E ↦ algebraMap E (𝔸f E) a) hi_star
  refine ⟨stdLattice.traceOneAdele * N + I,
    add_mem (mul_mem stdLattice.traceOneAdele_mem hN) hI_mem, ?_, -I, neg_mem hI_mem,
    fun u hu ↦ by simpa [h_supp u hu] using congr_arg (fun a : 𝔸f E ↦ a u) hI_sq⟩
  rw [star_add, star_mul, h_star, hI_star]
  linear_combination N * stdLattice.traceOneAdele_add_star (E := E)

/-- For a neighbour vector `x` at the finite place `w` (supported at `w`, with `ϖ x ∈ L`, `x ∉ L`
and `⟨x, x⟩` integral), some unitary element `ρ` supported on `w` and its conjugate maps the
neighbour `L₀ + Ô x` into the standard lattice `L` (`MapsNeighbour`). Here `L₀` is the set of
`z ∈ L` with `⟨x, z⟩` integral. The standing data `[WeilData E]` include a primitive 5040th root of
unity in the CM field `E`, so `E/E⁺` is unramified at the finite places. -/
lemma IsNeighbourVector.exists_mapsNeighbour [WeilData E] (hx : IsNeighbourVector w x) :
    ∃ ρ ∈ Gf.supportedOn n {w}, MapsNeighbour ρ x := by
  -- Let `x k` have a pole and let `y ∈ L` be the vector with `⟨y, z⟩ = z k` at `w` and `0`
  -- elsewhere. Reflect in `x + y` with the scalar `c = (x k + t)⁻¹`, where `t` has trace
  -- `⟨x, x⟩ + ⟨y, y⟩`.
  obtain ⟨k, hk⟩ : ∃ k : n, v (x k w) = exp 1 := hx.exists_v_eq
  set y : n → 𝔸f E := Pi.single k (star (singleAdele w 1)) with hy
  have hy_mem : y ∈ stdLattice E n :=
    single_mem_stdLattice (star_mem_Ô (singleAdele_mem_Ô (map_one v).le)) k
  have hy_dot (z : n → 𝔸f E) : star y ⬝ᵥ z = singleAdele w (z k w) := by
    rw [← singleAdele_one_mul, hy, Pi.star_single, star_star, single_dotProduct]
  have hyx : star y ⬝ᵥ x = x k := by
    rw [hy_dot]
    ext u
    rcases eq_or_ne u w with rfl | hu <;> simp [hx.eq_zero_of_ne k u, *]
  have h_real : star (star x ⬝ᵥ x + star y ⬝ᵥ y) = star x ⬝ᵥ x + star y ⬝ᵥ y := by
    rw [star_add, ← star_dotProduct, ← star_dotProduct]
  have h_supp (u : FinPlace E) (hu : u ≠ w) : (star x ⬝ᵥ x + star y ⬝ᵥ y) u = 0 := by
    simp [hy_dot, star_dotProduct_apply x, hu, hx.eq_zero_of_ne _ u hu]
  obtain ⟨t, ht, ht_trace, t', ht', h_inv⟩ :
      ∃ t ∈ Ô E, t + star t = star x ⬝ᵥ x + star y ⬝ᵥ y ∧
        ∃ t' ∈ Ô E, ∀ u : FinPlace E, u ≠ w → t' u * t u = 1 :=
    exists_add_star_eq (add_mem hx.norm_mem (stdLattice.star_dotProduct_mem hy_mem hy_mem)) h_real
      h_supp
  obtain ⟨c, hc, hc_mul, hcx⟩ : ∃ c ∈ Ô E, c * (x k + t) = 1 ∧ c • x ∈ stdLattice E n :=
    hx.exists_mul_add_eq_one hk ht ht' h_inv
  have h_dot : star (x + y) ⬝ᵥ x = star x ⬝ᵥ x + x k := by rw [star_add, add_dotProduct, hyx]
  have hc_trace : c + star c = star c * c * (star (x + y) ⬝ᵥ (x + y)) := by
    have hc_star : star (x k + t) * star c = 1 := by rw [← star_mul, hc_mul, star_one]
    have h_norm : star (x + y) ⬝ᵥ (x + y) = x k + t + star (x k + t) := by
      rw [dotProduct_add, h_dot, star_add x, add_dotProduct, star_dotProduct x y, hyx, star_add]
      linear_combination -ht_trace
    rw [h_norm]
    linear_combination -star c * hc_mul - c * hc_star
  have h_zero (a : FinPlace E) (ha : a ∉ ({w} : Set (FinPlace E)))
      (ha' : star a ∉ ({w} : Set (FinPlace E))) (i : n) : (x + y) i a = 0 := by
    rcases eq_or_ne i k with rfl | hi
    · simp [hy, hx.eq_zero_of_ne i a ha, singleAdele_of_ne ha']
    · simp [hy, hx.eq_zero_of_ne i a ha, hi]
  obtain ⟨ρ, hρ_supp, hρ⟩ : ∃ ρ ∈ Gf.supportedOn n {w},
      ∀ z : n → 𝔸f E, (ρ : Matrix n n (𝔸f E)) *ᵥ z = z - (c * (star (x + y) ⬝ᵥ z)) • (x + y) :=
    exists_quasiReflection h_zero hc_trace
  refine ⟨ρ, hρ_supp, fun z hz hxz ↦ ?_, ?_⟩
  · set s : 𝔸f E := star (x + y) ⬝ᵥ z with hs
    have hs_mem : s ∈ Ô E := by
      rw [hs, star_add, add_dotProduct]
      exact add_mem hxz (stdLattice.star_dotProduct_mem hz hy_mem)
    have h_eq : z - (c * s) • (x + y) = z - (s • c • x + (s * c) • y) := by
      rw [smul_add, mul_comm c s, mul_smul s c x]
    rw [hρ, ← hs, h_eq]
    exact sub_mem hz (add_mem (stdLattice.smul_mem_stdLattice hs_mem hcx)
      (stdLattice.smul_mem_stdLattice (mul_mem hs_mem hc) hy_mem))
  · have h_eq : x - (c * (star x ⬝ᵥ x + x k)) • (x + y) =
        (t - star x ⬝ᵥ x) • c • x - (c * (star x ⬝ᵥ x) + (c • x) k) • y := by
      ext1 j
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination -x j * hc_mul
    rw [hρ, h_dot, h_eq]
    exact sub_mem (stdLattice.smul_mem_stdLattice (sub_mem ht hx.norm_mem) hcx)
      (stdLattice.smul_mem_stdLattice (add_mem (mul_mem hc hx.norm_mem) (hcx k)) hy_mem)

/-! ### A finite family that serves all neighbours -/

/-- Let `x` be a neighbour vector at the finite place `w` and `c` a local unit. If `ρ` maps the
neighbour of `c x` into the standard lattice, then it does the same for the neighbour of `x`. -/
lemma MapsNeighbour.of_smul (hx : IsNeighbourVector w x) {c : LocField w} (hc : v c = 1)
    (hρ : MapsNeighbour ρ (singleAdele w c • x)) : MapsNeighbour ρ x where
  mulVec_mem_of_dot_mem z hz hxz := by
    refine hρ.mulVec_mem_of_dot_mem z hz ?_
    rw [star_smul, smul_dotProduct]
    exact mul_mem (star_mem_Ô (singleAdele_mem_Ô hc.le)) hxz
  mulVec_mem := by
    have h_eq : x = singleAdele w c⁻¹ • singleAdele w c • x := by
      have hc_ne : c ≠ 0 := v.ne_zero_iff.1 (by simp [hc])
      ext j u
      rcases eq_or_ne u w with rfl | hu <;> simp [hx.eq_zero_of_ne j u, *]
    rw [h_eq, mulVec_smul]
    exact stdLattice.smul_mem_stdLattice (singleAdele_mem_Ô (by simp [hc])) hρ.mulVec_mem

omit [DecidableEq n] in
/-- If two neighbour vectors `b` and `x` at the finite place `w` differ by a vector of the standard
lattice, then the polar residue of `s = ⟨b, x - b⟩`, the residue of `ϖ s` at `w`, lies in the set
`neighbourResidues w` of such residues for `s` supported at `w` with a pole of order at
most one and with integral trace. -/
lemma IsNeighbourVector.polarResidue_dot_sub_mem (hb : IsNeighbourVector w b)
    (hx : IsNeighbourVector w x) (h_sub : x - b ∈ stdLattice E n) :
    polarResidue ((star b ⬝ᵥ (x - b)) w) ∈ neighbourResidues w := by
  refine ⟨_, hb.star_dotProduct_sub_eq_zero_of_ne hx, hb.v_star_dotProduct_le h_sub, ?_, rfl⟩
  have h_trace : star b ⬝ᵥ (x - b) + star (star b ⬝ᵥ (x - b)) =
      star x ⬝ᵥ x - star b ⬝ᵥ b - star (x - b) ⬝ᵥ (x - b) := by
    simp only [← star_dotProduct, star_sub, sub_dotProduct, dotProduct_sub]
    ring
  rw [h_trace]
  exact sub_mem (sub_mem hx.norm_mem hb.norm_mem) (stdLattice.star_dotProduct_mem h_sub h_sub)

/-- Let the neighbour vectors `x₁` and `x₂` at the finite place `w` be congruent to the neighbour
vector `b` modulo the standard lattice. If `⟨b, x₁ - b⟩` and `⟨b, x₂ - b⟩` have the same polar
residue (the residue of `ϖ` times the component at `w`) and `ρ` maps the neighbour of `x₁` into the
lattice, then it does the same for the neighbour of `x₂`. -/
lemma MapsNeighbour.of_polarResidue_eq {x₁ x₂ : n → 𝔸f E} (hb : IsNeighbourVector w b)
    (hx₁ : IsNeighbourVector w x₁) (hx₂ : IsNeighbourVector w x₂)
    (h_sub₁ : x₁ - b ∈ stdLattice E n) (h_sub₂ : x₂ - b ∈ stdLattice E n)
    (h_res : polarResidue ((star b ⬝ᵥ (x₂ - b)) w) = polarResidue ((star b ⬝ᵥ (x₁ - b)) w))
    (hρ : MapsNeighbour ρ x₁) : MapsNeighbour ρ x₂ := by
  have h_sub : x₂ - x₁ ∈ stdLattice E n := by simpa using sub_mem h_sub₂ h_sub₁
  have hb_dot : star b ⬝ᵥ (x₂ - x₁) ∈ Ô E := by
    rw [← sub_sub_sub_cancel_right x₂ x₁ b, dotProduct_sub]
    exact mem_Ô_of_eq_zero_of_ne (w := w)
      (fun u hu ↦ by
        rw [finAdele_sub_apply, hb.star_dotProduct_sub_eq_zero_of_ne hx₁ u hu,
          hb.star_dotProduct_sub_eq_zero_of_ne hx₂ u hu, sub_zero])
      ((polarResidue_eq_iff (hb.v_star_dotProduct_le h_sub₂) (hb.v_star_dotProduct_le h_sub₁)).1
        h_res)
  have hx₁_dot : star x₁ ⬝ᵥ (x₂ - x₁) ∈ Ô E := by
    have h_eq : star x₁ ⬝ᵥ (x₂ - x₁) = star b ⬝ᵥ (x₂ - x₁) + star (x₁ - b) ⬝ᵥ (x₂ - x₁) := by
      rw [← add_dotProduct, ← star_add, add_sub_cancel]
    rw [h_eq]
    exact add_mem hb_dot (stdLattice.star_dotProduct_mem h_sub h_sub₁)
  refine ⟨fun z hz hxz ↦ hρ.mulVec_mem_of_dot_mem z hz ?_, ?_⟩
  · have h_eq : star x₁ ⬝ᵥ z = star x₂ ⬝ᵥ z - star (x₂ - x₁) ⬝ᵥ z := by
      rw [← sub_dotProduct, ← star_sub, sub_sub_cancel]
    rw [h_eq]
    exact sub_mem hxz (stdLattice.star_dotProduct_mem hz h_sub)
  · rw [← add_sub_cancel x₁ x₂, mulVec_add]
    exact add_mem hρ.mulVec_mem (hρ.mulVec_mem_of_dot_mem _ h_sub hx₁_dot)

/-- There is a family of unitary elements supported on the finite place `w` and its conjugate,
indexed by pairs of a line in `k_w^n` (`k_w` is the residue field at `w`) and a class in
`neighbourResidues w` (the residues of `ϖ s` for `s` supported at `w` with a pole of order at most
one and integral trace). For every neighbour vector `x` at `w`, some member of the family maps the
neighbour `L₀ + Ô x` into the standard lattice `L`. Here a neighbour vector is supported at `w`, has
`ϖ x ∈ L` and `x ∉ L` for a uniformiser `ϖ`, and has integral norm `x* x`, and `L₀` is the set of
`z ∈ L` with `⟨x, z⟩` integral. -/
theorem exists_family_mapsNeighbour [WeilData E] (w : FinPlace E) :
    ∃ ρ : Projectivization (ResField w) (n → ResField w) × neighbourResidues w → Gf E n,
      (∀ p : Projectivization (ResField w) (n → ResField w) × neighbourResidues w,
        ρ p ∈ Gf.supportedOn n {w}) ∧
      ∀ x : n → 𝔸f E, IsNeighbourVector w x →
        ∃ p : Projectivization (ResField w) (n → ResField w) × neighbourResidues w,
          MapsNeighbour (ρ p) x := by
  -- Choose a base vector `b ℓ` on each line `ℓ` that occurs, and then one quasi-reflection for
  -- all `x ≡ b ℓ` with a given polar residue of `⟨b ℓ, x - b ℓ⟩`.
  have h_base (ℓ : Projectivization (ResField w) (n → ResField w)) :
      ∃ b : n → 𝔸f E, ∀ (x : n → 𝔸f E) (hx : IsNeighbourVector w x), hx.line = ℓ →
        ∃ hb : IsNeighbourVector w b, hb.line = ℓ := by
    by_cases h_ex : ∃ (b : n → 𝔸f E) (hb : IsNeighbourVector w b), hb.line = ℓ
    · exact h_ex.imp fun b hb_line _ _ _ ↦ hb_line
    · exact ⟨0, fun x hx h_line ↦ absurd ⟨x, hx, h_line⟩ h_ex⟩
  choose b hb_base using h_base
  have h_refl (p : Projectivization (ResField w) (n → ResField w) × neighbourResidues w) :
      ∃ ρ ∈ Gf.supportedOn n {w}, IsNeighbourVector w (b p.1) →
        ∀ x : n → 𝔸f E, IsNeighbourVector w x → x - b p.1 ∈ stdLattice E n →
          polarResidue ((star (b p.1) ⬝ᵥ (x - b p.1)) w) = p.2 → MapsNeighbour ρ x := by
    by_cases h_ex : ∃ x : n → 𝔸f E, IsNeighbourVector w x ∧ x - b p.1 ∈ stdLattice E n ∧
      polarResidue ((star (b p.1) ⬝ᵥ (x - b p.1)) w) = p.2
    · obtain ⟨x₁, hx₁, h_sub₁, h_res₁⟩ := h_ex
      -- The quasi-reflection of one such `x₁` serves all others.
      obtain ⟨ρ, hρ_supp, hρ⟩ := hx₁.exists_mapsNeighbour
      exact ⟨ρ, hρ_supp, fun hb x₂ hx₂ h_sub₂ h_res₂ ↦
        hρ.of_polarResidue_eq hb hx₁ hx₂ h_sub₁ h_sub₂ (h_res₂.trans h_res₁.symm)⟩
    · exact ⟨1, one_mem _, fun _ x hx h_sub h_res ↦ absurd ⟨x, hx, h_sub, h_res⟩ h_ex⟩
  choose ρ hρ_supp hρ using h_refl
  refine ⟨ρ, hρ_supp, fun x hx ↦ ?_⟩
  obtain ⟨hb, h_line⟩ := hb_base hx.line x hx rfl
  obtain ⟨c, hc, h_sub⟩ := hb.exists_smul_sub_mem hx h_line
  set x' : n → 𝔸f E := singleAdele w c • x
  have hx' : IsNeighbourVector w x' := hx.smul hc
  let p : Projectivization (ResField w) (n → ResField w) × neighbourResidues w :=
    (hx.line, ⟨polarResidue ((star (b hx.line) ⬝ᵥ (x' - b hx.line)) w),
      hb.polarResidue_dot_sub_mem hx' h_sub⟩)
  exact ⟨p, (hρ p hb x' hx' h_sub rfl).of_smul hx hc⟩

/-! ### One step towards the standard lattice -/

/-- If the unitary element `γ` does not stabilise the standard lattice `L` (that is, lies outside
`stdLevel`), then at some finite place `w` where `γ` has a nontrivial component, `γ L` holds a
neighbour vector: a vector supported at `w`, outside `L`, in `L` after multiplication by a
uniformiser, and with integral norm. -/
theorem exists_isNeighbourVector_mulVec (hγ : γ ∉ stdLevel E n) :
    ∃ w : FinPlace E, γ.atPlace w ≠ 1 ∧
      ∃ z ∈ stdLattice E n, IsNeighbourVector w ((γ : Matrix n n (𝔸f E)) *ᵥ z) := by
  -- Take a column `j` with a pole at `w` and scale it so that its largest pole has order one.
  obtain ⟨i, j, w, h_pole⟩ : ∃ (i j : n) (w : FinPlace E),
      1 < v ((γ : Matrix n n (𝔸f E)) i j w) := by simpa [mem_stdLevel, mem_Ô] using hγ
  set g : n → LocField w := fun a ↦ (γ : Matrix n n (𝔸f E)) a j w with hg
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_max_image Finset.univ (fun a : n ↦ v (g a)) ⟨i, Finset.mem_univ i⟩
  have hk_pole : 1 < v (g k) := h_pole.trans_le (hk i (Finset.mem_univ i))
  set s : LocField w := (uniformizer w).val⁻¹ * (g k)⁻¹ with hs
  have hs_le : v s ≤ 1 := by
    rw [hs, v_uniformizer_inv_mul_le_one_iff, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hk_pole
  set z : n → 𝔸f E := Pi.single j (singleAdele w s) with hz_def
  have hz : z ∈ stdLattice E n := single_mem_stdLattice (singleAdele_mem_Ô hs_le) j
  have h_val (a : n) :
      v (((γ : Matrix n n (𝔸f E)) *ᵥ z) a w) = exp 1 * (v (g a) * (v (g k))⁻¹) := by
    have h_apply : ((γ : Matrix n n (𝔸f E)) *ᵥ z) a w = g a * s := by simp [hz_def, hg]
    rw [h_apply, hs, map_mul, map_mul, map_inv₀, map_inv₀, v_uniformizer, WithZero.exp_neg, inv_inv,
      mul_left_comm]
  have h_atPlace : γ.atPlace w ≠ 1 := fun h_one ↦ by
    have h_apply : (γ : Matrix n n (𝔸f E)) i j w = (1 : Matrix n n (LocField w)) i j :=
      congr_arg (fun g : GL n (LocField w) ↦ g.val i j) h_one
    rcases eq_or_ne i j with rfl | hij <;> simp [*] at h_pole
  refine ⟨w, h_atPlace, z, hz,
    { eq_zero_of_ne := fun a u hu ↦ by simp [hz_def, hu]
      v_le := fun a ↦ (h_val a).trans_le
        (mul_le_of_le_one_right' (mul_inv_le_one_of_le₀ (hk a (Finset.mem_univ a)) zero_le))
      exists_v_eq := ⟨k, by rw [h_val, mul_inv_cancel₀ (zero_lt_one.trans hk_pole).ne', mul_one]⟩
      norm_mem := by
        rw [stdLattice.star_mulVec_dotProduct_mulVec]
        exact stdLattice.star_dotProduct_mem hz hz }⟩

/-- One step lowers the index. For `ρ`, `γ` in the finite adelic unitary group over the CM field `E`
with Weil data, let `z` be in the standard lattice `L` and let `γ z` be a neighbour vector at the
finite place `w`: it is supported at `w`, `ϖ (γ z) ∈ L` and `γ z ∉ L` for a uniformiser `ϖ` at `w`,
and its norm is integral. If `ρ` maps its neighbour `L₀ + Ô (γ z)` into `L`, where `L₀` is the set
of `y ∈ L` with `(γ z)* y` integral, then `q_w |Δ(ρ γ)|² ≤ |Δ(γ)|²`, where `q_w` is the order of the
residue field at `w` and `|Δ(g)|²` (`Δ` is `finMultiplier`) is the index of `L ∩ g⁻¹ L` in `L`. -/
theorem q_mul_norm_finMultiplier_mul_sq_le [WeilData E] {z : n → 𝔸f E} (hz : z ∈ stdLattice E n)
    (h_vec : IsNeighbourVector w ((γ : Matrix n n (𝔸f E)) *ᵥ z))
    (hρ : MapsNeighbour ρ ((γ : Matrix n n (𝔸f E)) *ᵥ z)) :
    w.q * ‖finMultiplier (ρ * γ)‖ ^ 2 ≤ ‖finMultiplier γ‖ ^ 2 := by
  -- With `H = L ∩ γ⁻¹ L` and `K = L ∩ (ρ γ)⁻¹ L` we have `H ≤ K`, and the multiples of `z` give
  -- `q_w` different classes in `K / H`.
  set H : AddSubgroup (n → 𝔸f E) :=
    (stdLattice E n).comap ((γ : Matrix n n (𝔸f E)).mulVecLin : (n → 𝔸f E) →+ (n → 𝔸f E)) ⊓
      stdLattice E n
  set K : AddSubgroup (n → 𝔸f E) :=
    (stdLattice E n).comap (((ρ * γ : Gf E n) : Matrix n n (𝔸f E)).mulVecLin :
      (n → 𝔸f E) →+ (n → 𝔸f E)) ⊓ stdLattice E n
  have hH_index : ‖finMultiplier γ‖ ^ 2 = H.relIndex (stdLattice E n) := by
    rw [norm_finMultiplier_sq, AddSubgroup.inf_relIndex_right]
  have hK_index : ‖finMultiplier (ρ * γ)‖ ^ 2 = K.relIndex (stdLattice E n) := by
    rw [norm_finMultiplier_sq, AddSubgroup.inf_relIndex_right]
  have mem_K {a : n → 𝔸f E} : a ∈ K ↔
      (ρ : Matrix n n (𝔸f E)) *ᵥ (γ : Matrix n n (𝔸f E)) *ᵥ a ∈ stdLattice E n ∧
        a ∈ stdLattice E n := by
    rw [mulVec_mulVec]
    rfl
  have h_le : H ≤ K := fun a ⟨hγa, ha⟩ ↦ mem_K.2 ⟨hρ.mulVec_mem_of_dot_mem _ hγa
    (by simpa [stdLattice.star_mulVec_dotProduct_mulVec] using stdLattice.star_dotProduct_mem ha
          hz), ha⟩
  have h_tower : H.relIndex K * K.relIndex (stdLattice E n) = H.relIndex (stdLattice E n) :=
    AddSubgroup.relIndex_mul_relIndex H K _ h_le inf_le_right
  have h_finite : Finite (K ⧸ H.addSubgroupOf K) := by
    refine Nat.finite_of_card_ne_zero (left_ne_zero_of_mul (h_tower.trans_ne ?_))
    simpa [← Nat.cast_ne_zero (R := ℝ), ← hH_index] using finMultiplier_ne_zero γ
  obtain ⟨σ, hσ⟩ := (IsLocalRing.residue_surjective (R := LocInt w)).hasRightInverse
  have h_mem (a : ResField w) : singleAdele w (σ a : LocField w) • z ∈ K := by
    refine mem_K.2 ⟨?_, stdLattice.smul_mem_stdLattice (singleAdele_mem_Ô (σ a).prop) hz⟩
    rw [mulVec_smul, mulVec_smul]
    exact stdLattice.smul_mem_stdLattice (singleAdele_mem_Ô (σ a).prop) hρ.mulVec_mem
  let classOf (a : ResField w) : K ⧸ H.addSubgroupOf K :=
    (⟨singleAdele w (σ a : LocField w) • z, h_mem a⟩ : K)
  have h_inj : Function.Injective classOf := by
    intro a a' h_eq
    obtain ⟨h_diff, -⟩ : -(singleAdele w (σ a : LocField w) • z) +
        singleAdele w (σ a' : LocField w) • z ∈ H :=
      AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 h_eq)
    have h_smul : (-singleAdele w (σ a : LocField w) + singleAdele w (σ a' : LocField w)) •
        ((γ : Matrix n n (𝔸f E)) *ᵥ z) ∈ stdLattice E n := by
      simpa [add_smul, mulVec_add, mulVec_smul, mulVec_neg] using h_diff
    exact (hσ a).symm.trans ((h_vec.residue_eq_of_smul_mem h_smul).trans (hσ a'))
  have h_card : w.q ≤ H.relIndex K :=
    (card_ResField w).ge.trans (Nat.card_le_card_of_injective classOf h_inj)
  rw [hH_index, hK_index, ← h_tower, Nat.cast_mul]
  gcongr
end Reflection

end New.SiegelWeil
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.OneVector.FinitePlaceDensity
attribute [-instance] _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local measure bounds and local densities at a finite place

Local measure estimates at a finite place, and Fourier inversion for local densities near a
hermitian quadric. A finite place `New.Floors.IntegralPlace A` is a place `New.Floors.Place A` (a
ring with involution, Haar measure, modulus `modulus`, character `ψ`, an element `τ` with
`τ + star τ = 1`, a skew unit δ = `skewUnit` and a Haar measure ν = `skewMeasure` on the skew
elements) with a compact open ring of integers `R` of volume `1`.

## Main definitions and results

* `New.Floors.IntegralPlace.exists_content`, `New.Floors.IntegralPlace.contentIndex`: the content of
  a vector with a unit entry, and its index.
* `New.Floors.IntegralPlace.lintegral_contentIndex_pow_le`: if `New.idealZeta integers μ ≤ 2` and
  the dimension is large enough, the integral of a power of the index of a block of coordinates over
  the vectors v with βv integral is at most `New.idealZeta integers μ` times a power of
  `(modulus β)⁻¹`.
* `New.Floors.IntegralPlace.topEichler`, `New.Floors.IntegralPlace.orbitPoint_topEichler`: an
  explicit isometry `g` of `T.splitGram` with `FloorGroups.orbitPoint 𝔰.top g` (that is `g⁻¹ z` for
  the last frame vector `z`) equal to `e`. With `l` the index of `z`, it is built from a vector `u`
  such that h(u, y) = `y l` for all `y` and `u l = 0`. The equation holds if h(e, e) = h(z, z) and
  `e l` is a unit.
* `New.Floors.IntegralPlace.ascConv_mconv_unfolding`: the mass of a coset of the congruence subgroup
  `New.unitaryLevel`.
* `New.Floors.IntegralPlace.setIntegral_eq_slab`,
  `New.Floors.Place.IsDisintegration.setLIntegral_slab`: orthogonality of characters reduces the cut
  double integral to the mass of a slab, and that mass is an integral of masses of quadrics.
* `New.Floors.IntegralPlace.integral_skewMeasure_eq_toReal_lintegral`,
  `New.Floors.IntegralPlace.enorm_localDensity_le`: let `f ≥ 0` be continuous of compact support.
  Let `J` be hermitian, let the measures `l b` on the quadrics disintegrate Haar measure along
  `x ↦ x* J x` (`New.Floors.Place.IsDisintegration`), and let `ψ` be trivial on traces. If the outer
  integral converges absolutely, the local density of `f` at `δ⁻¹ t` is the integral of `f` against
  `l t`. Its norm is always at most this integral.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.idealZeta`: The ideal zeta sum ∑ [R : I]^(−s) over the ideals I of finite index in R, for a
  natural number s, with values in [0, ∞].
* `New.Shape.BesselIndex`: The index set of the basis e₁, …, e_ϱ, x_i (i in κ), z, e*₁, …, e*_ϱ.

## Relation to the literature

Known; see `Lib.SiegelWeil.OneVector.SiegelClassSum`, `Lib.Adelic.Adeles.Basic` and
`Lib.Adelic.Witt.IwasawaDecomposition` for sources.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.Ring _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.SemilocalField

section Local

variable (A : Type) [SemilocalField A] [StarRing A]

variable {A}

namespace IntegralPlace

variable [P : IntegralPlace A]

/-! ### Volumes of fractional ideals and lattices -/

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The principal congruence subgroups `unitaryLevel integers g J` (the `k` with `k`, `k⁻¹` and
`g⁻¹ (k - 1)` integral) of the unitary group `U J` of the matrix `J` are open for every unit `g`,
and the one of level `1` is compact. -/
theorem unitaryLevel_open_compact {J : Matrix ι ι A} :
    (∀ {g : Aˣ}, (unitaryLevel integers g J).IsOpen) ∧ IsCompact
      (unitaryLevel integers 1 J : Set (U J)) := by
  -- Both conditions, `k ∈ GL(integers)` and `g⁻¹ • (k - 1)` integral, are open because `integers`
  -- is.
  refine ⟨(isOpen_intGL isOpen_O).preimage_val.and isOpen_O.matrix.preimage_of_continuous, ?_⟩
  -- At level 1 the group is the trace of the compact `GL(O)` on the closed subgroup `U J`.
  rw [unitaryLevel_one]
  exact (isCompact_intGL isCompact_O).preimage_val (isClosed_U J)

/-! ### The content of a vector -/

end IntegralPlace

end Local

namespace IntegralPlace

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {𝔰 : Shape}

/-! ### Eichler maps to the last frame vector -/
/-- Let `z` be the last frame vector, `l` its index, `h` the form and `v = e - z`. This is the
matrix of the scaled Eichler map `1 + u h(v, ·) - (e l)⁻¹ (v + s u) h(u, ·)` along `u`, where
`s = h(v, e) - τ (h(e, e) - h(z, z))` and `τ = P.element`. It is the identity if `e l` is not a
unit. -/
noncomputable def topEichlerMatrix (T : 𝔰.Form A) (u e : 𝔰.BesselIndex → A) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex A :=
  let l : 𝔰.BesselIndex := 𝔰.besselFrame 𝔰.top
  let z : 𝔰.BesselIndex → A := Pi.single l 1
  let h (x y : 𝔰.BesselIndex → A) : A := star x ⬝ᵥ T.splitGram *ᵥ y
  1 + inverse (e l) • (vecMulVec (e l • u) (star (e - z) ᵥ* T.splitGram) -
    vecMulVec (e - z + (h (e - z) e - P.element * (h e e - h z z)) • u) (star u ᵥ* T.splitGram))

variable {T : 𝔰.Form A} {e : 𝔰.BesselIndex → A} [IsHermitianUnit T.splitGram]

/-- If pairing with `u` under the Gram matrix `T.splitGram` reads the coordinate at the last frame
vector `z` and this coordinate of `u` is zero, the scaled Eichler map attached to `e` along `u` is
an isometry of `T.splitGram`. -/
lemma gram_topEichlerMatrix {u : 𝔰.BesselIndex → A}
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) (e : 𝔰.BesselIndex → A) :
    (topEichlerMatrix T u e)ᴴ * T.splitGram * topEichlerMatrix T u e = T.splitGram := by
  have pair_left (y : 𝔰.BesselIndex → A) :
      star u ⬝ᵥ T.splitGram *ᵥ y = y (𝔰.besselFrame 𝔰.top) := by
    simp [dotProduct_mulVec, hu_dual]
  have pair_right (y : 𝔰.BesselIndex → A) :
      star y ⬝ᵥ T.splitGram *ᵥ u = star (y (𝔰.besselFrame 𝔰.top)) := by
    rw [← star_dotProduct_mulVec_comm IsHermitianUnit.conjTranspose_eq, pair_left]
  -- It is enough that `h(Mx, My) = h(x, y)` for the matrix `M` of the map, a scalar identity. If
  -- `e l` is not a unit, its inverse is `0` and `M = 1`.
  have h_isometry (x y : 𝔰.BesselIndex → A) :
      star (topEichlerMatrix T u e *ᵥ x) ⬝ᵥ T.splitGram *ᵥ (topEichlerMatrix T u e *ᵥ y) =
        star x ⬝ᵥ T.splitGram *ᵥ y := by
    -- The rules that would evaluate `T.splitGram *ᵥ z` and `star z` are switched off.
    simp [topEichlerMatrix, vecMulVec_mulVec, ← dotProduct_mulVec, ↓op_smul_eq_smul, pair_left,
      pair_right, -mulVec_single, -Pi.star_single, add_mulVec, smul_mulVec, sub_mulVec, mulVec_add,
      mulVec_sub, mulVec_smul]
    grind [star_dotProduct_mulVec_comm, IsHermitianUnit.conjTranspose_eq, inverse_non_unit,
      besselFrame_top]
  ext i j
  have h_row : (topEichlerMatrix T u e)ᴴ i = star ((topEichlerMatrix T u e).col i) := rfl
  rw [mul_mul_apply, h_row]
  simpa [col] using h_isometry (Pi.single i 1) (Pi.single j 1)

section Eichler

variable {u : 𝔰.BesselIndex → A}
  (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
  (hu_last : u (𝔰.besselFrame 𝔰.top) = 0)

include hu_dual hu_last

/-- The scaled Eichler map along `u` attached to `e`, as an element of the unitary group. -/
noncomputable def topEichler (e : 𝔰.BesselIndex → A) : T.G :=
  U.of IsHermitianUnit.isUnit (topEichlerMatrix T u e) (gram_topEichlerMatrix hu_dual hu_last e)

end Eichler

/-! ### Cosets of congruence subgroups -/

end IntegralPlace

/-! ### Fourier inversion for local densities -/

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.NamedData
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

omit [Fintype n] [DecidableEq n] in
/-- The translation vector `finVec (idem U.conjClosure • y)` vanishes at every place of `T` and of
its conjugate when `U ∪ Ū` is disjoint from `T`: there the idempotent of `U ∪ Ū` is `0`. -/
lemma finVec_idem_smul_snd_eq_zero_of_disjoint {U T : Set (FinPlace E)}
    (hUT : Disjoint U.conjClosure T) (y : n → 𝔸f E) :
    ∀ i : n, ∀ w ∈ T.conjClosure, (finVec (idem U.conjClosure • y) i).2 w = 0 := by
  intro i w hw
  have hw_not : w ∉ U.conjClosure := by grind [star_star]
  simp [finVec, idem_of_notMem hw_not]

attribute [local semireducible] _root_.GRHReadable.New.Space.schrodingerOp in
/-- If the set T of finite places is disjoint from S ∪ S̄, then Ψ ⊗ vac, named at S, with
vac = `V.vacElem` the vacuum vector of 𝒮(V), is fixed by the projection P^T. -/
lemma projOn_schrodingerOp_vacElem {T : Set (FinPlace E)} (hT : Disjoint S.conjClosure T) :
    V.projOn T (V.schrodingerOp S Ψ V.vacElem) = V.schrodingerOp S Ψ V.vacElem := by
  -- The projection commutes with translations by vectors that vanish at `T` and its conjugate
  -- (`projOn_rho`), and it fixes the vacuum.
  have h_comm (y : n → 𝔸f E) (f : 𝒮 V) :
      V.projOn T (V.ϱ (finVec (idem S.conjClosure • y)) f) =
        V.ϱ (finVec (idem S.conjClosure • y)) (V.projOn T f) :=
    V.projOn_rho (finVec_idem_smul_snd_eq_zero_of_disjoint hT y) f
  simp [schrodingerOp, h_comm, heisenbergCombination, Finsupp.sum]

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
-- module Solutions.GRHReadable.Lib.Weil.TameGaussSum
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame local characters, integral frames and the local Gauss sum

`F` is a ring satisfying `New.SemilocalField`, modelled on a finite product of non-archimedean local
fields. Its integers are `O`, of volume one, and `ϖ` is a uniformiser. `New.invOnUnits χ` is `χ⁻¹`
on the units of `O` and zero elsewhere. `New.TameLocalChar χ` says that on `O`, `New.invOnUnits χ`
is a primitive character `η` of a finite ring `R` composed with a surjection `π` from `O` onto `R`
with kernel `ϖ O`. The file proves basic facts on such characters, introduces integral frames, and
shows that the Fourier transform of `New.invOnUnits χ` over `O` is γ·χ(ϖ t) when ϖ t is an integral
unit and zero otherwise, for some constant γ with ‖γ‖² = 1 / card R.

The quadratic Gauss sum that gives the product rule of the Weil representation at the finite places
is a different one; it is in `Lib.Weil.Construction.FiniteCocycle`.

## Main definitions and results

* `New.Exchange.IntegralFrame`: an integral basis in three blocks of columns `K, I, L` with its dual
  basis; `New.Exchange.IntegralFrame.blockRelations` lists the relations between the blocks.
* `New.Exchange.exists_local_gauss_sum`: the Fourier transform of the inverse of a tamely ramified
  character χ, cut off to the units, equal to γ·χ(ϖ t) when ϖ t is an integral unit and zero
  otherwise, for some γ with ‖γ‖² = 1 / card R.
* `New.Exchange.IntegralFrame.stdDatum`: the function x ↦ G(x (K I)) on integral matrices x, zero
  elsewhere.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.HasIntegralConductor`: The additive character ψ is continuous and has conductor O: ψ is
  trivial on tO exactly when t lies in O.
* `New.IsIntegralUnit` x: x lies in O and has an inverse in O. `New.IsIntMatrix` O M: every entry of
  the matrix M lies in O.

## Relation to the literature

Known result: Gauss sums of a character of the determinant over matrix rings. Only one-dimensional
ramified characters are treated, and the exact value is not computed. For matrices over a finite
ring, the eigen-relation, the vanishing at singular index and the modulus are proved in another file
(`New.Exchange.exists_matrixFourier_eq_mul_inv_det`, used here). This file proves the scalar case
over the integers of a product of local fields, with the modulus. Source: T. Kondo, On Gaussian sums
attached to the general linear groups over finite fields, J. Math. Soc. Japan 15 (1963) 244–255; for
the scalar case over finite rings, E. Lamprecht, Math. Nachr. 9 (1953), see K. Conrad, Gauss and
Jacobi sums on finite fields and Z/mZ, §4; for the local scalar case, Tate's thesis §2.5.

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

/-! ## First facts on tame local characters -/

/-! ## Integral frames and the local Gauss sum -/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.SemilocalField _root_.Fintype

attribute [local instance low] Fintype.ofFinite

-- `Type _` lets each declaration fix the universe of `F`: some need `Type`, others stay general.
variable {F : Type _} [SemilocalField F] {m n p a : Type} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p]

open scoped _root_.Classical in
/-- The local Gauss sum. Let `F` be semilocal, with Haar measure giving `O` volume one. Let `χ` be
tame, that is, `χ⁻¹` on the units of `O` is the pullback of a primitive character of the finite
residue ring `R = O / ϖ`, and let `ψ` be a continuous additive character of conductor `O`, so that
`ψ` is trivial on `t O` exactly when `t ∈ O`. Then there is `γ` such that (a)
`‖γ‖ ^ 2 = (card R)⁻¹`, and (b) for every `t`, the integral over `O` of the product of
`invOnUnits χ x` (which is `χ⁻¹` on the units and `0` elsewhere) and `ψ (t x)` equals `γ χ(ϖ t)`
if `ϖ t` is a unit of `O`, and `0` otherwise. -/
lemma exists_local_gauss_sum {χ : MulChar F ℂ} (hχ : TameLocalChar χ) {ψ : AddChar F ℂ}
    (hψ : HasIntegralConductor ψ) :
    ∃ γ : ℂ,
      -- (a) the size of the Gauss sum
      ‖γ‖ ^ 2 = (Nat.card hχ.ResidueRing : ℝ)⁻¹ ∧
      -- (b) the Fourier transform of `invOnUnits χ` on the integers
      ∀ t : F,
        ∫ x : F in (O : Subring F), invOnUnits χ x * ψ (t * x) =
          if IsIntegralUnit ((ϖ : Fˣ) * t) then γ * χ ((ϖ : Fˣ) * t) else 0 := by
  -- Averaging over translates by representatives of `ResidueRing = O / ϖ` turns the integral into
  -- the Gauss sum `Γ` of `resChar` on the finite ring `ResidueRing`, seen as `1 × 1` matrices.
  -- The primitive additive character `φ` of the ring has `φ (reduction x) = ψ (ϖ⁻¹ * x)`.
  obtain ⟨hψ_cont, hψ_cond⟩ := hψ
  obtain ⟨φ, hφ_prim, hφψ⟩ := exists_primitive_residue_addChar
    hχ.reduction_surjective_and_eq_zero_iff hψ_cond
  obtain ⟨h_prim, hη⟩ := hχ.isPrimitive_resChar_and_invOnUnits_eq
  have h_cont : Continuous (invOnUnits χ) := hχ.isLocallyConstant_invOnUnits.continuous
  let S (y : Matrix Unit Unit hχ.ResidueRing) : ℂ := hχ.resChar y.det
  obtain ⟨Γ, h_norm, h_fourier⟩ := exists_matrixFourier_eq_mul_inv_det (a := Unit) hφ_prim h_prim
  have h_twist (y : Matrix Unit Unit hχ.ResidueRing) :
      matrixFourier φ S y = Γ * hχ.resChar⁻¹ y.det * S 1 :=
    h_fourier S (by simp [S, -det_unique]) y
  refine ⟨Γ / card hχ.ResidueRing, by simpa [field] using h_norm, fun t ↦ ?_⟩
  let f (x : F) : ℂ := invOnUnits χ x * ψ (t * x)
  suffices h_div : ∫ x in (O : Subring F), f x =
      Γ / card hχ.ResidueRing / invOnUnits χ ((ϖ : Fˣ) * t) by rw [h_div, div_invOnUnits]
  have h_shift (s : F) (hs : s ∈ O) :
      ∫ x in (O : Subring F), f (s + x) = ∫ x in (O : Subring F), f x :=
    setIntegral_add_left_eq_self_of_mem (M := O.toAddSubgroup) f hs
  by_cases ht : (ϖ : Fˣ) * t ∈ O
  · let rep : hχ.ResidueRing → (O : Subring F) :=
      Function.surjInv hχ.reduction_surjective_and_eq_zero_iff.1
    let u : hχ.ResidueRing := hχ.reduction ⟨(ϖ : Fˣ) * t, ht⟩
    -- on `O`, the function `f` factors through `ResidueRing`
    have h_factor (z : (O : Subring F)) :
        f z = hχ.resChar (hχ.reduction z) * φ (u * hχ.reduction z) := by
      simp [f, u, hη, ← map_mul, hφψ, mul_assoc]
    have h_sum (x : (O : Subring F)) : ∑ r, f (rep r + x) = hχ.resChar⁻¹ u * Γ := by
      -- `r + reduction x` runs over the residue ring, that is, over the `1 × 1` matrices
      calc ∑ r, f (rep r + x) = matrixFourier φ S (u • 1) :=
            sum_equiv (.trans (.addRight (hχ.reduction x)) uniqueEquiv.symm) _ _ fun r ↦ by
              simpa [S, rep, Function.surjInv_eq, trace] using h_factor (rep r + x)
        _ = hχ.resChar⁻¹ u * Γ := by simpa [S, mul_comm] using h_twist (u • 1)
    have h_avg : (∫ x in (O : Subring F), f x) * card hχ.ResidueRing = hχ.resChar⁻¹ u * Γ := by
      calc (∫ x in (O : Subring F), f x) * card hχ.ResidueRing
        _ = ∑ r, ∫ x in (O : Subring F), f (rep r + x) := by simp [h_shift, mul_comm]
        _ = ∫ x in (O : Subring F), ∑ r, f (rep r + x) :=
          (integral_finsetSum _ fun r _ ↦
            ContinuousOn.integrableOn_compact isCompact_O (by fun_prop)).symm
        _ = ∫ _ : F in (O : Subring F), hχ.resChar⁻¹ u * Γ :=
          setIntegral_congr_fun isCompact_O.measurableSet fun x hx ↦ h_sum ⟨x, hx⟩
        _ = hχ.resChar⁻¹ u * Γ := by simp [volume_O, Measure.real]
    simpa [f, u, hη ⟨_, ht⟩, MulChar.inv_apply_eq_inv', field] using h_avg
  · -- translating by `ϖ * s` multiplies the integral by `ψ (ϖ * t * s)`, which is not always `1`
    have h_zero : ∫ x in (O : Subring F), f x = 0 := by
      by_contra h_ne
      refine ht ((hψ_cond _).1 fun s hs ↦ (mul_eq_right₀ h_ne).1 ?_)
      simpa [f, hχ.invOnUnits_uniformizer_mul_add, hs, mul_add, ψ.map_add_eq_mul,
        integral_const_mul,
        mul_left_comm _ (ψ _), mul_left_comm t, mul_assoc] using h_shift _ (O.mul_mem ϖ_mem hs)
    simp [h_zero, invOnUnits, IsIntegralUnit, ht]

end New.Exchange

/-!
## Multiplicativity of the character cut off to units

`New.invOnUnits_mul`: `New.invOnUnits χ` is multiplicative on `O`, since a product in `O` is a unit
exactly when both factors are.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Set end GRHReadable.Set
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

/-! ### The Gram determinant of two frames -/

/-! ### The map to pairs of middle coordinates, and the link -/

/-- The link of `γ`. Let `X` be the span of `e₁, …, e_ϱ`. A vector is orthogonal to `X` if its last
block of coordinates vanishes, and then its middle block is its class in `X^⊥/X`. The link is the
module of the pairs (class of `t`, class of `γ⁻¹ t`) for `t` orthogonal to `X` and to `γ X`. A pair
is written as one function on `𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex`. -/
def link : Submodule R (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → R) :=
  ((isotropicFramePair γ)ᴴ * T.splitGram).mulVecLin.ker.map (linkMatrix γ).mulVecLin

end LinkDefs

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

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.Orthonormality
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Normalisation of a Bessel function and of its cut

Let `W` be an integrable Bessel function on G₁ whose type is an irreducible representation of the
compact group `U(κ)`. The operator `∫ W ⊗ W^*` over 𝖴∖G₁ commutes with this representation, so it
is a scalar, and its trace is the squared L² norm of `W`.

* `New.BesselSystem.orthonormal`: for the full function of a Bessel system the operator is `1`, so
  its coordinates are orthonormal in L²(𝖴∖G₁).
* `New.IsCutPair.exists_integral_cut_mul_conj_eq`: for the cut function it is a scalar between `0`
  and `1`.
* `New.IsCutPair.lintegral_sq_inner_cut_le`: the upper bound, tested on a vector.

Notions from other files:

* `New.Shape.G₁`: the unitary group G₁ of the complex hermitian form given by a shape; `U(κ)` is
  the unitary group of the standard positive form on the index set κ of the shape, embedded in G₁
  by `New.RealPlace.embedH`.
* `New.besselQuotMeasure`: the measure on G₁ that computes integrals over 𝖴∖G₁, where 𝖴 is the
  unipotent group `New.Shape.Form.besselU`.
* `New.IsBesselFunction`: a bounded measurable function on G₁ that transforms on the left by a
  fixed character under 𝖴 and by a unitary representation, its type, under `U(κ)`.
* `New.IsCutPair`: a Bessel function (`.full`) whose squared L² norm is the dimension of its
  value space, and its cut (`.cut`): a Bessel function that vanishes outside a region of bounded
  size, is close to it in L² and agrees with it where the size is small.
* `New.BesselSystem`: a cut pair of irreducible type, with further bounds.

## Relation to the literature

See `New.Spanning.Bessel.CutTailBound` for related work.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.ComplexConjugate

/-- Let `W` be a cut pair on G₁: a Bessel function `W .full` and its cut `W .cut`, a Bessel function
that vanishes outside a region whose size is bounded by a power of `b`. By hypothesis a power of the
scaled size, with an exponent proportional to `f` and a base at least 1, times the norm of either
function lies below a majorant `A` of finite integral. Hence the cut function is integrable over
𝖴∖G₁. -/
lemma New.IsCutPair.integrable_cut {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I] {b : ℝ}
    {f : ℕ} {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {W : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I)} (hW : IsCutPair b f rep W) :
    Integrable (W .cut) besselQuotMeasure := by
  -- The function lies below the decay majorant `A`, whose integral is finite.
  obtain ⟨A, a, hA⟩ : ∃ (A : 𝔰.G₁ → ENNReal) (a : ENNReal), IsDecayMajorant b f W A a :=
    hW.exists_majorant
  have h_le (y : 𝔰.G₁) : ‖W .cut y‖ₑ ≤ A y := by
    have h_one_le_weight : 1 ≤ ENNReal.ofReal (scaledBesselLength y b ^ (3 * 𝔰.r ^ 3 * f)) :=
      ENNReal.one_le_ofReal.2 (one_le_pow₀ (one_le_scaledBesselLength y b))
    exact (le_mul_of_one_le_left' h_one_le_weight).trans (hA.pow_mul_enorm_le .cut y)
  have h_fin : ∫⁻ y, A y ∂besselQuotMeasure < ⊤ := by
    obtain rfl | ha := eq_or_ne a 0
    · have h_zero (y : 𝔰.G₁) : A y = 0 := le_zero_iff.1 (hA.le_bound y)
      simp [h_zero]
    · have h_mul : a * ∫⁻ y, A y ∂besselQuotMeasure < ⊤ :=
        hA.bound_mul_lintegral_le.trans_lt (by finiteness)
      exact ENNReal.lt_top_of_mul_ne_top_right h_mul.ne ha
  exact ⟨(W .cut).continuous.aestronglyMeasurable, (lintegral_mono h_le).trans_lt h_fin⟩
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Levels
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Place data, floor measures and depth

A place datum `F` fixes a unit M, a compact set K and a basis adapted to the frame. The group
measure is built floor by floor: floor `l ≤ ϱ` chooses the frame vector f_l on its quadric and an
element of the Heisenberg group along it, and floor ϱ + 1 carries the measure of H. The letters
Y^(l), K and M are those of the head of `New.Spanning.Frames.Lengths`.

Notions from other files:
* G = `T.G` is the unitary group of `T.splitGram`, a hermitian form with ϱ = `𝔰.ϱ` hyperbolic pairs
  e_a, e*_a; its basis vectors are indexed by `𝔰.BesselIndex`, and n = `𝔰.n` is ϱ + 1.
* G^(l) = `floorGroup l` is the group of isometries that fix the basis vectors of floor below l;
  H = `besselH` is G^(ϱ+1).
* R^(l) = `partialUnitriangularGroup l` is the group of isometries that are unitriangular on the
  first l frame vectors, and U = `besselU` is the Bessel unipotent group.
* `orbitPoint b g` is the vector g⁻¹ f_b, where f_b is the frame vector of floor b, and
  `F.floorQuadricMeasure b` is the measure on the quadric through f_b.
* η_l = `heisenbergMeasure l` is the measure of the Heisenberg group of floor l, and `weylLaw l` is
  a measure carried by the inverse Weyl elements of floor l.

## Main definitions and results

* `New.Floors.PlaceData`, `New.Floors.PlaceData.floorMeasure`, `New.Floors.PlaceData.groupMeasure`:
  the data and the measures.
* `New.Floors.PlaceData.IsNear`, `New.Floors.PlaceData.IsStable`,
  `New.Floors.PlaceData.stableProducts`, `New.Floors.PlaceData.depth`,
  `New.Floors.PlaceData.depthWeight`: points near K, stable vectors, their products with e_a, depth
  and the weight.
* `New.Floors.PlaceData.measurePreserving_orbitPoint`: a floor measure maps to the measure of the
  quadric.
* `New.Floors.PlaceData.partialGroupMeasure_mconv_dirac`,
  `New.Floors.PlaceData.lintegral_partialGroupMeasure_weylElem_inv_mul`: invariance on the right,
  and invariance under a Weyl element on the left for the lower floors, for integrals of functions
  fixed on the left by G^(j), when the group measure is Haar.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

section LevelGauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.BesselIndex _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.Function _root_.Function _root_.Filter

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] {𝔰 : Shape} (T : 𝔰.Form A) (m : ℕ)
  [IsHermitianUnit T.splitGram] {l i j : ℕ}

/-!
## Place data, floor measures and their invariance

`New.Floors.descConv σ a i` is the convolution `σ (a + i - 1) ∗ ⋯ ∗ σ a`, and `η_l` is
`New.Floors.Place.heisenbergMeasure l`.
-/

variable {ι T m} {ν ρ : Measure T.G} [SFinite ν] [SFinite ρ]
  {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞} (F : PlaceData ι T m) (b : Fin 𝔰.n)

namespace PlaceData

/-- The map `orbitPoint 𝔰.top`, σ ↦ σ⁻¹ f_ϱ with f_ϱ = z the last frame vector, carries
`F.topFloorMeasure`, the measure of the top floor that is part of the place data `F`, to
`F.floorQuadricMeasure 𝔰.top`, the measure on the top quadric. -/
lemma map_orbitPoint_topFloorMeasure (F : PlaceData ι T m) :
    F.topFloorMeasure.map (orbitPoint 𝔰.top) = F.floorQuadricMeasure 𝔰.top :=
  F.topFloorMeasure_mem_and_map_eq.right

/-- The measure `F.measureH` is invariant under right translation by H = `besselH`. -/
lemma measureH_mconv_dirac (F : PlaceData ι T m) {s : T.G} (hs : s ∈ besselH) :
    F.measureH ∗ₘ dirac s = F.measureH := by
  obtain ⟨-, h_right, -⟩ := F.measureH_mem_and_invariant_and_le_one
  exact h_right s hs

/-- For every g, the h with h g ∈ U K, that is u h g ∈ K for some u in U, have mass at most 1 for
`F.measureH`. Here U = `besselU` is the Bessel unipotent group and K = `F.boxSet`. -/
lemma measureH_setOf_mul_mem_boxSet_le_one (g : T.G) :
    F.measureH {h : T.G | ∃ u ∈ besselU, u * (h * g) ∈ F.boxSet} ≤ 1 := by
  obtain ⟨-, -, h_mass⟩ := F.measureH_mem_and_invariant_and_le_one
  exact h_mass g

/-- `partialGroupMeasure l i` convolves the Heisenberg and floor measures of the i floors from l on.
For l + i = ϱ + 2 it is invariant under right translation by G^(l)
(`partialGroupMeasure_mconv_dirac`). -/
abbrev partialGroupMeasure : ℕ → ℕ → Measure T.G :=
  descConv fun a : ℕ ↦ heisenbergMeasure a ∗ₘ F.floorMeasure a

/-- The measure (η_{ϱ+1}∗θ_{ϱ+1}) ∗ ⋯ ∗ (η₀∗θ₀) on the unitary group, the convolution over all
floors, where η_a = `heisenbergMeasure a` and θ_a = `F.floorMeasure a`. -/
abbrev groupMeasure : Measure T.G := F.partialGroupMeasure 0 (𝔰.ϱ + 2)

variable {F}

/-- The enumeration of the basis of V_a, the span of the basis vectors of floor at least a: first
the hyperbolic pair e_a, e*_a, then the basis vectors of the higher floors. -/
def floorIndexEnum (a : Fin 𝔰.ϱ) :
    Fin 2 ⊕ {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → 𝔰.BesselIndex :=
  ![.inl a, eStar a] ⊕ᵥ Subtype.val

/-- The Gram matrix of the basis vectors of floor at least l. -/
def upperGram (l : ℕ) :
    Matrix {i : 𝔰.BesselIndex // l ≤ floorOf i} {i : 𝔰.BesselIndex // l ≤ floorOf i} A :=
  T.splitGram.submatrix Subtype.val Subtype.val

/-- The enumeration `floorIndexEnum a` of the basis of V_a has no repetitions. -/
lemma floorIndexEnum_injective (a : Fin 𝔰.ϱ) : Injective (floorIndexEnum a) := by
  -- the only coincidences to exclude are those of `e_a`, `e*_a` with a higher pair
  suffices (∀ c : Fin 𝔰.ϱ, a < c → a ≠ c) ∧ ∀ c : Fin 𝔰.ϱ, a < c → c ≠ a by
    simpa [floorIndexEnum, Injective] using this
  exact ⟨fun c hc ↦ hc.ne, fun c hc ↦ hc.ne'⟩

/-- The enumeration `floorIndexEnum a` lists exactly the basis indices of floor at least a. -/
lemma mem_range_floorIndexEnum (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex) :
    i ∈ Set.range (floorIndexEnum a) ↔ a.val ≤ floorOf i := by
  have h_le (c : Fin 𝔰.ϱ) : c = a ∨ a < c ↔ a ≤ c := by rw [le_iff_eq_or_lt, eq_comm]
  obtain c | (k | z) | c := i
  · -- `e_c` is listed if `c = a` or `a < c`
    simp [floorIndexEnum, h_le]
  · -- the middle indices other than `z` have floor `n`
    have ha : a.val ≤ 𝔰.n := by grind
    simp [floorIndexEnum, ha]
  · -- `z` has floor ϱ
    simp [floorIndexEnum]
  · -- `e*_c` is listed if `c = a` or `a < c`
    simp [floorIndexEnum, h_le]

omit [IsHermitianUnit T.splitGram] [TopologicalSpace A] [MeasureSpace A] [Place A] in
/-- In the basis `floorIndexEnum a` of V_a, the form `T.splitGram` is a hyperbolic plane plus the
form `upperGram (a + 1)` on the higher floors. -/
lemma gram_inclMatrix_floorIndexEnum (a : Fin 𝔰.ϱ) :
    (inclMatrix A (floorIndexEnum a))ᴴ * T.splitGram * inclMatrix A (floorIndexEnum a) =
      planeSumGram (upperGram (T := T) (a + 1)) := by
  rw [gram_inclMatrix]
  -- the pair of floor `a` is orthogonal to the higher pairs
  suffices (∀ c : Fin 𝔰.ϱ, a < c → a = c → (1 : A) = 0) ∧
      ∀ c : Fin 𝔰.ϱ, a < c → c = a → (1 : A) = 0 by
    simpa [floorIndexEnum, upperGram, ← ext_iff] using this
  exact ⟨fun c hc h ↦ absurd h hc.ne, fun c hc h ↦ absurd h hc.ne'⟩

/-- Let a < ϱ, let t be a unit, u a vector on the floors above a and β skew. The point ((t, t u), β)
of the chart `flatChart` of the quadric h(v, v) = 0 for a hyperbolic plane plus `upperGram (a + 1)`
is sent by `inclMatrix A (floorIndexEnum a)` to the image of e_a under the product of the Heisenberg
element `heisenbergElem a (u, β)` and the Weyl element `floorWeyl a t`. -/
lemma inclMatrix_mulVec_flatChart_eq_heisenbergElem_mulVec (a : Fin 𝔰.ϱ) (t : Aˣ)
    (u : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) (β : skewAdjoint A) :
    inclMatrix A (floorIndexEnum a) *ᵥ
        flatChart (upperGram (T := T) (a + 1)) 0 ((t, t.val • u), β) =
      (heisenbergElem (T := T) a (u, β)).val.val *ᵥ
        (floorWeyl a t.val : T.G).val.val *ᵥ Pi.single (.inl a) 1 := by
  have h_weyl : (floorWeyl a t.val : T.G).val.val *ᵥ Pi.single (.inl a) 1 =
      Pi.single (eStar a) t.val := by
    ext i
    simp [floorWeyl, weylOn, level, ← Pi.single_apply, col_apply']
  -- `c = h(u, u)`, written with the Gram matrix of the higher floors or after extension by zero
  set c : A := star u ⬝ᵥ upperGram (T := T) (a + 1) *ᵥ u with hc
  have h_form : star (inclMatrix A Subtype.val *ᵥ u) ⬝ᵥ T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ u
      = c := by
    rw [hc, upperGram, ← gram_inclMatrix, star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec]
  -- the coordinates of the chart point, where `h(t u, t u) = t̄ t c`
  have h_chart : flatChart (upperGram (T := T) (a + 1)) 0 ((t, t.val • u), β) =
      ![(β - element * c) * t, t] ⊕ᵥ t.val • u := by
    have h_cancel : Ring.inverse (star t.val) * star t.val = 1 :=
      Ring.inverse_mul_cancel _ t.isUnit.star
    have h_scale : star (t.val • u) ⬝ᵥ upperGram (T := T) (a + 1) *ᵥ t.val • u =
        star t.val * (t * c) := by
      simp [mulVec_smul, hc, mul_left_comm]
    rw [flatChart, h_scale]
    congr 2
    rw [ZeroMemClass.coe_zero]
    linear_combination (-element * t * c) * h_cancel
  have h_incl (x y : A) (w : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) :
      inclMatrix A (floorIndexEnum a) *ᵥ (![x, y] ⊕ᵥ w) =
        Pi.single (eStar a) y + inclMatrix A Subtype.val *ᵥ w + x • Pi.single (.inl a) 1 := by
    ext i
    simp [floorIndexEnum, inclMatrix, mulVec_apply_eq_sum, Pi.single_apply, Matrix.one_apply,
      add_comm, add_assoc]
    -- the two sums differ only in their `Fintype` instances
    congr!
  rw [h_chart, h_incl, mulVec_smul, h_weyl, heisenbergElem_mulVec, h_form]
  simp [inclMatrix_val_mulVec, ↓splitGram_col]

end PlaceData

end LevelGauge

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Setup
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-! ### The maps between the groups, and terms -/

/-- The set of terms over (c, s, c'): rational γ such that h_c⁻¹ γ h_c' lies in K and has
reduction s. -/
def termsOver (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) : Set (S.G E) :=
  {γ : S.G E | ∃ k : S.latticeStabilizer, S.reduction k = s ∧ k.val = S.translateByClassReps c c' γ}

/-! ### Boxes, Bessel kernels, dimensions and second moments -/

/-- The number `b ^ (37 n)`, the radius of the boxes `frameBox` in which the terms near the frame
are counted. -/
def frameBoxRadius : ℝ := S.b ^ (37 * 𝔰.n)

/-! ### The standing hypotheses -/

/-! ### Discreteness, cutoffs and amplitudes -/

/-- The rational points of the unitary group form a countable set. -/
instance instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG : Countable (S.G E) := Units.val_injective.injOn.injective.countable

/-! ### Scales, Gram matrices and the covolume -/

/-- The absolute value of κ_v = `realM v` is `S.M * ‖Φ v ϖ‖ / (2π)`, where ϖ = `S.deltaE` is the
generator of the different and `Φ v` is the chosen complex embedding at `v`. -/
lemma abs_realM_eq (v : InfinitePlace E) : |S.realM v| = S.M * ‖Φ v S.deltaE‖ / (2 * π) := by
  simpa [abs_of_pos pi_pos] using congrArg (fun z : ℂ ↦ ‖z‖) (S.coe_realM v)

/-! ### The level as a unit, and conditions on reductions and on sets of terms -/

/-- A set T of rational elements is stable if, for all rational points u, u' of 𝖴 and every γ,
u⁻¹γu' lies in T if and only if γ does. -/
def IsStable (T : Set (S.G E)) : Prop :=
  ∀ᵉ (u ∈ besselU) (u' ∈ besselU) (γ : S.G E), u⁻¹ * γ * u' ∈ T ↔ γ ∈ T

end Filling

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Box
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The box

Let `S : Filling E 𝔰` be admissible data for a CM field `E` and a shape `𝔰`, with `M = S.M` the
level and `b = S.b`. Consider the tuples of complex numbers, one for each infinite place, modulo
`M 𝓞_E`, and fix a measurable set `D` of representatives, each coordinate of each point of `D`
having modulus at most `b ^ 26`.

An archimedean point `y` is reduced if the entries above the diagonal of its triangular matrix
`S.ratTriangle y` lie in `D`. It is boxed if it is reduced and lies in the cut at every place `v`,
that is, `besselLength (y v) ≤ b ^ (6 n + 2)`, where `n = 𝔰.n = 𝔰.ϱ + 1`.

Notions from other files:
* `frameVector z a`: for `z` in `𝔰.G₁`, the image of the `a`-th frame vector under `z⁻¹`;
  `orthoFrame z` is the result of the Gram–Schmidt process on these vectors.
* `gramSchmidtMatrix z`: the unitriangular matrix of the coefficients of `frameVector z` in
  `orthoFrame z`; `S.ratTriangle` reads it in the rational frame.
* `besselLength z`: the infimum of `‖s * z‖ + 1` over `s` in the Bessel subgroup.
* `frameBox r`: the points at which all frame vectors have length at most `r`.

## Main definitions and results

* `New.Filling.exists_isResidueDomain`: such a set `D` exists.
* `New.Filling.boxedPoints`: the boxed points.
* `New.Filling.mul_mem_boxedPoints_iff`: invariance under the unipotent elements fixing the frame.
* `New.Filling.mem_frameBox_of_mem_boxedPoints`: at a boxed point the frame vectors have length at
  most `b ^ (37 n)`.
-/

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.ENNReal

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  {D : Set (InfinitePlace E → ℂ)}

variable (S) in
/-- The boxed points: the archimedean points `y` that are reduced for a chosen set satisfying
`New.Filling.IsResidueDomain` (one exists for admissible data) and lie in the cut at every infinite
place `v`, that is, `besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2)`. -/
def boxedPoints : Set (InfinitePlace E → 𝔰.G₁) :=
  {y ∈ S.reducedPoints (Classical.epsilon S.IsResidueDomain) |
    ∀ v : InfinitePlace E, InCut (y v) S.b}

end New.Filling
end GRHReadable
end


