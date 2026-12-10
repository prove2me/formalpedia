-- Prove2me | Definitions.hex_3a.hex_a5.Def_GRHReadableT038
-- name    : GRHReadableT038
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:15:10.057636+00:00
-- url     : https://prove2.me/theorems/3aa5fa1b-092d-5547-988e-09dee2987c8c
-- title:
--   Definitions bundle GRHReadableT038 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 54 declarations of that development: 4 definitions, 1 instance and 49 theorems. The definitions and types are `GRHReadable.New.PEL.IsGoodAt`, `GRHReadable.New.Variety.GUPlus`, `GRHReadable.New.Variety.ModuliPoint.act`, `GRHReadable.New.Variety.ResiduePlace.residueValue`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.Places.TameInertia`, `Lib.Cohomology.Etale.DenseSubfunctors`, `Lib.Cohomology.Etale.EllAdicCohomology`, `Lib.Cohomology.Etale.FilteredLimits`, `Lib.Cohomology.Etale.ProperFunctors`, `Lib.Cohomology.ProperBaseChange.PlaceSpace`, `Lib.Cohomology.ProperBaseChange.SubringSplitting`, `Lib.Cohomology.ProperBaseChange.Theorem`, `Lib.General.Algebra.LongExactSequences`, `Lib.General.LinearAlgebra.IntegralLattices`, `Lib.LocalGL.Iwahori.ParahoricStructure`, `Lib.PadicComparison.Completion`, `Lib.PadicComparison.Descent.TestCovers`, `Lib.PadicHodge.Crystalline.Basic`, `Lib.PadicHodge.Kisin.Bicommutant`, `Lib.PadicHodge.Kisin.Charts`, `Lib.Shimura.ThetaModuli.PELThetaTori`, `Lib.Shimura.Uniformisation.AdelicFrames`.
--
--   **Imports.** It imports the bundles `GRHReadableT023`, `GRHReadableT024`, `GRHReadableT025`, `GRHReadableT026`, `GRHReadableT028` and `GRHReadableT029` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT053`, `GRHReadableT054`, `GRHReadableT055`, `GRHReadableT056`, `GRHReadableT057`, `GRHReadableT058` and `GRHReadableT059`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_20.hex_3e.Def_GRHReadableT023
import Definitions.hex_72.hex_66.Def_GRHReadableT024
import Definitions.hex_50.hex_95.Def_GRHReadableT025
import Definitions.hex_64.hex_0e.Def_GRHReadableT026
import Definitions.hex_fb.hex_02.Def_GRHReadableT028
import Definitions.hex_a1.hex_58.Def_GRHReadableT029

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystalline and potentially crystalline representations and admissibility

This file concerns a representation `ρ` of a group `Γ` on an `R`-module `T`. The group `Γ` carries a
homomorphism `j` (the field `toGp` of `New.Period.OverGp`) with open image in the Galois group
`New.Gp p` of `ℚ_[p]`. Tensor products are over `ℤ_[p]` and the period ring is `New.Period.Bmax`;
the class `ThePrime p` makes `p` a prime (it supplies the `Fact p.Prime` needed by `OverGp`).

"Near `1`" means along the filter `New.Period.nearOne`, which takes the place of passing to a finite
extension. Let `B` be a `ℤ_[p]`-algebra with an action of `New.Gp p`. The diagonal action
`New.Period.tensorAction` of `g` on `B ⊗ T` is `j(g) ⊗ ρ(g)`. For a filter `F` on `Γ`,
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by the diagonal action for
`F`-almost all `g`. `New.Period.IsAdmissible ρ F` says that for `B = Bmax` this set spans `B ⊗ T`
over `B`.

## Main definitions and results

* `New.Period.IsCrystalline`, `New.Period.IsPotentiallyCrystalline`: the vectors of `Bmax ⊗ T` fixed
  by `Γ`, or fixed near `1` (`New.Period.Dpcris`), span `Bmax ⊗ T`.
* `New.Period.crysCocycles`: the functions `Γ → T` that become coboundaries in `Bmax ⊗ T`.
* `New.Period.hodgeTateMaps`, `New.Period.HasJumps`: Hodge–Tate maps `T → ℂ_[p]` of weight `u` along
  `γ : R → ℂ_[p]`, and the multiset of weights counted with the dimensions of these spaces.
* `New.Period.IsWeilPair`, `New.Period.linearFrob`, `New.Period.IsKilledBy`: the action of `φ ^ m s`
  on `Dpcris`, extended linearly, and the polynomials over `R` that annihilate it.
* `New.Period.IsAdmissible.tate_twist`, `New.Period.isAdmissible_of_cyclotomicGp_zpow`: twists by
  powers of the cyclotomic character, through the unit of `New.Period.exists_tate_twist_unit`.
* `New.Period.equivFun_tensorAction`: in the coordinates given by a finite basis `e` of `T`, the
  diagonal action is `New.Period.coordAction`.

Notions from other files:
* `New.Period.Bmax`: the period ring B⁺[1/μ] (Colmez's B_max), used here in place of B_cris.
* `New.Period.FrobGal`: the monoid ℕ × `Gp p`; on the period rings with a Frobenius `φ`, the pair
  `(n, g)` acts as `φ ^ n ∘ g`.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity`, `Lib.PadicHodge.BlochKato` and
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Period

/-! ## Crystalline representations, Hodge–Tate weights and linear Frobenius -/

section Defs

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module _root_.DistribSMul _root_.RingHomClass

attribute [instance] GroupOverGp.group GroupOverGp.overGp

export OverGp (toGp)

/-! ### Periods and crystalline cocycles -/

/-! ### Weil pairs and potentially crystalline representations -/

end Defs

/-! ### Hodge–Tate jumps and the linear Frobenius -/

/-!
## The filter near 1, fixed fields and embeddings of Q̄_p in ℂ_p

* `New.Period.flat_padicInt_of_algebra_padic`: a `ℚ_p`-algebra is flat over `ℤ_p`.
* `New.Period.nearOne_eq_nhds_one`: if `toGp` is an open embedding, the filter near `1` on `Γ` is
  the filter of neighbourhoods of `1`.
* `New.Period.localFieldOf`: the subfield of Q̄_p fixed by the image of `toGp`.
-/

end New.Period

/-!
## An order instance, and base change of bilinear pairings

The ideals of `O^♭` are linearly ordered, and a `ℤ_p`-bilinear pairing extends to `A ⊗ T`
compatibly with maps `ψ ⊗ f`.
-/

namespace New.Period

/-!
## Admissibility: equivariant maps, finer filters, pull-back, Tate twists

* `New.Period.periodTensorMap`, `New.Period.tensorAction_periodTensorMap`: the map `b ⊗ x ↦ b ⊗ f x`
  and the diagonal actions.
* `New.Period.fixedPeriods.periodTensorMap_mem`,
  `New.Period.IsAdmissible.periodTensorMap_mem_span_fixedPeriods`: transfer along equivariant maps.
* `New.Period.IsAdmissible.mono`, `New.Period.IsAdmissible.tate_twist`,
  `New.Period.IsPotentiallyCrystalline.comp`: finer filters, Tate twists and pull-back.
-/

section Admissible

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Module _root_.Function _root_.GRHReadable.Set _root_.Set _root_.Multiplicative _root_.TensorProduct.AlgebraTensorModule

variable {p : ℕ} [ThePrime p]
  {Γ R T R' T' : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [CommRing R'] [AddCommGroup T'] [Module R' T']
  [Algebra ℤ_[p] R'] [Module ℤ_[p] T'] [IsScalarTower ℤ_[p] R' T'] [𝒥 : OverGp Γ p]
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {F F' : Filter Γ}
  {B B' M : Type*} [CommRing B] [Algebra ℤ_[p] B] [Monoid M] [MulSemiringAction M B]
  [SMulCommClass M ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B'] [MulSemiringAction M B']
  [SMulCommClass M ℤ_[p] B'] [Algebra B B'] [IsScalarTower ℤ_[p] B B'] [SMulDistribClass M B B']
  {f : T →ₗ[ℤ_[p]] T'} {Γ' : Type*} [Group Γ'] (φ : Γ' →* Γ) (m n : M) (g k : End R T)

/-! ### The semilinear maps `tensorAction` -/

/-- Let `f : T → T'` be `ℤ_p`-linear with `f ∘ g = g' ∘ f`. Then for every `m` in `M`,
`New.Period.periodTensorMap` commutes with the actions `b ⊗ x ↦ m b ⊗ g x` on `B ⊗ T` and
`b ⊗ x ↦ m b ⊗ g' x` on `B' ⊗ T'`. This needs the action of `M` on `B'` to be compatible with the
`B`-algebra structure of `B'`. -/
lemma tensorAction_periodTensorMap {g : End R T} {g' : End R' T'}
    (hf : ∀ x : T, f (g x) = g' (f x)) (m : M) (x : B ⊗[ℤ_[p]] T) :
    tensorAction B' m g' (periodTensorMap B B' f x) =
      periodTensorMap B B' f (tensorAction B m g x) := by
  induction x with
  | add y z hy hz => simp only [map_add, hy, hz]
  | _ => simp [hf, tensorAction, periodTensorMap]

/-! ### Criteria for admissibility and its stability -/

/-- If `f` intertwines `ρ g` and `ρ' g` for all `g` in a set of `F` (hypothesis `hf`), then
`b ⊗ x ↦ b ⊗ f x` sends periods of `ρ` in `B` fixed along `F` to periods of `ρ'` in `Bmax` fixed
along `F`. -/
lemma fixedPeriods.periodTensorMap_mem (hf : ∀ᶠ g : Γ in F, ∀ x : T, f (ρ g x) = ρ' g (f x))
    [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B]
    [Algebra B Bmax] [IsScalarTower ℤ_[p] B Bmax] [SMulDistribClass (Gp p) B Bmax]
    {x : B ⊗[ℤ_[p]] T} (hx : x ∈ fixedPeriods ρ B F) :
    periodTensorMap B Bmax f x ∈ fixedPeriods ρ' Bmax F := by
  filter_upwards [hx, hf] with g hx_fixed hf_equivariant
  rw [tensorAction_periodTensorMap hf_equivariant, hx_fixed]

/-- Let `ρ` and `σ` be representations on `T` of the group `Γ`, which maps to `Gp p` (`p` the
prime) by `j = toGp` of the instance `𝒥`; `χ g` is the cyclotomic character of `j(g)`. Let `σ` be
the twist `χ ^ c • ρ` (hypothesis `hσ`). Then some unit `t` of `Bmax` turns, by multiplication,
the action of `(n, j(g))` (that is, `φ ^ n ∘ j(g)` on `Bmax`) through `ρ` into the action through
`σ`, up to the factor `p ^ (-n c)`, with `p` the unit `Bmax.pUnit`. -/
lemma exists_tate_twist_unit (c : ℤ)
    (hσ : ∀ (g : Γ) (x : T), σ g x = ((χ g ^ c : ℤ_[p]ˣ) : ℤ_[p]) • ρ g x) :
    ∃ t : Bmaxˣ, ∀ (n : ℕ) (g : Γ) (y : Bmax ⊗[ℤ_[p]] T),
      tensorAction Bmax (ofAdd n, toGp g) (σ g) ((t : Bmax) • y) =
        ((t * Bmax.pUnit ^ (n * -c) : Bmaxˣ) : Bmax) •
          tensorAction Bmax (ofAdd n, toGp g) (ρ g) y := by
  -- Take `t = τ ^ (-c)`, where `φ τ = p τ` and `g τ = χ(g) τ` (`exists_tPeriod`): then
  -- `(n, toGp g)` multiplies `t` by `p ^ (-n c) χ(g) ^ (-c)`, whose second factor cancels the
  -- `χ(g) ^ c` in `σ`.
  obtain ⟨τ, h_assoc, h_phi, h_gal⟩ : ∃ τ : Amax, Associated (algebraMap Ainf Amax mu * p) τ ∧
      frobEnd τ = p * τ ∧ ∀ g : Gp p, g • τ = (cyclotomicGp g : ℤ_[p]) • τ :=
    exists_tPeriod
  -- `τ` is associated to the product `μ * p`, and both `μ` and `p` are units of `Bmax`
  have h_mu_unit : IsUnit (algebraMap Ainf Bmax mu) := by
    simpa only [one_smul] using isUnit_smul_of_dvd_mu (1 : FrobGal) (dvd_refl mu)
  obtain ⟨u, hu⟩ : IsUnit (algebraMap Amax Bmax τ) := by
    refine (h_assoc.map (algebraMap Amax Bmax)).isUnit ?_
    rw [map_mul, map_natCast, ← IsScalarTower.algebraMap_apply, ← Bmax.coe_pUnit]
    exact h_mu_unit.mul Bmax.pUnit.isUnit
  refine ⟨u ^ (-c), fun n g y ↦ ?_⟩
  -- `φ` commutes with `g` and with multiplication by `p`, so `φ ^ n (g τ) = p ^ n • g τ`
  have h_frob_smul : frobEnd (toGp g • τ) = p • (toGp g • τ) := by simp [← smul_frobEnd, h_phi]
  have h_iter : ((ofAdd n, toGp g) : FrobGal) • τ = (fun a : Amax ↦ p • a)^[n] (toGp g • τ) := by
    rw [FrobGal.smul_def]
    exact Commute.iterate_eq_of_map_eq (map_nsmul frobEnd p) n h_frob_smul
  -- `(n, toGp g)` multiplies `u` by `p ^ n χ(g)`
  have h_act : u * Bmax.pUnit ^ (n : ℤ) * (χ g).map (algebraMap ℤ_[p] Bmax).toMonoidHom =
      u.map (MulDistribMulAction.toMonoidHom _ (ofAdd n, toGp g)) := by
    ext
    -- By `hu`, `h_iter` and `h_gal`, both sides are products of `τ`, `p ^ n` and `χ(g)` in `Bmax`.
    suffices h_ring : algebraMap Amax Bmax τ * (p : Bmax) ^ n *
        algebraMap ℤ_[p] Bmax (cyclotomicGp (toGp g) : ℤ_[p]) =
        (p : Bmax) ^ n * (algebraMap ℤ_[p] Bmax (cyclotomicGp (toGp g) : ℤ_[p]) *
          algebraMap Amax Bmax τ) by
      simpa [hu, h_iter, h_gal, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, Bmax.coe_pUnit]
        using h_ring
    ring
  -- rewrite `t * p ^ (n * -c)` as `(((n, g) • u) * χ(g)⁻¹) ^ (-c)`
  rw [zpow_mul, ← mul_zpow, eq_mul_inv_of_mul_eq h_act]
  -- On `b ⊗ x`, both sides are `((n, g) • (u ^ (-c) * b)) χ(g) ^ c ⊗ ρ g x` by `hσ`.
  induction y with
  | add y z hy hz => simp only [smul_add, map_add, hy, hz]
  | _ => simp [hσ, mul_zpow, ← map_zpow, tensorAction, smul_tmul', mul_smul]

/-- `tensorAction` for the pair `(1, g)` of `FrobGal` is `tensorAction` for `g`: `φ ^ 0` is the
identity. -/
lemma tensorAction_mk_one (g : Gp p) (f : End R T) :
    tensorAction Bmax ((1, g) : FrobGal) f = tensorAction Bmax g f := rfl

/-- Let `ρ` be a representation of `Γ` on `T`, where `Γ` maps to Gal(ℚ̄_p/ℚ_p) by `j`. Say `ρ` is
admissible along a filter `F` on `Γ` if the elements of `Bmax ⊗ T` fixed by `j(g) ⊗ ρ(g)` for
`F`-almost all `g` span `Bmax ⊗ T` over `Bmax`. If `ρ` is admissible along `F`, then so is every
Tate twist `σ = χ ^ c • ρ` (hypothesis `hσ`, with `χ` the cyclotomic character and `c` an integer).

For `F = ⊤` and `F = nearOne Γ`, this says that crystalline and potentially crystalline
representations are stable under twists by powers of the cyclotomic character. -/
lemma IsAdmissible.tate_twist (h_adm : IsAdmissible ρ F) (c : ℤ)
    (hσ : ∀ (g : Γ) (x : T), σ g x = ((χ g ^ c : ℤ_[p]ˣ) : ℤ_[p]) • ρ g x) :
    IsAdmissible σ F := by
  -- Multiplication by the unit `t` of `exists_tate_twist_unit` carries the periods of `ρ` fixed
  -- along `F` to those of `σ`.
  obtain ⟨t, h_twist⟩ := exists_tate_twist_unit c hσ
  -- for `n = 0` the pair `(0, toGp g)` acts as `toGp g`, and the factor `Bmax.pUnit ^ 0` is `1`
  have h_twist_zero (g : Γ) (y : Bmax ⊗[ℤ_[p]] T) :
      tensorAction Bmax (toGp g) (σ g) ((t : Bmax) • y) =
        (t : Bmax) • tensorAction Bmax (toGp g) (ρ g) y := by
    simpa [tensorAction_mk_one] using h_twist 0 g y
  have h_fix : ∀ y ∈ fixedPeriods ρ Bmax F, (t : Bmax) • y ∈ fixedPeriods σ Bmax F := by
    intro y hy
    filter_upwards [hy] with g hg
    rw [h_twist_zero, hg]
  have h_le : span Bmax (fixedPeriods ρ Bmax F) ≤ span Bmax (fixedPeriods σ Bmax F) :=
    span_le.mpr fun y hy ↦ (smul_mem_iff_of_isUnit _ t.isUnit).mp (subset_span (h_fix y hy))
  exact eq_top_mono h_le h_adm

/-- Let `ρ` be admissible along `F` and let `f` intertwine `ρ g` and `ρ' g` for all `g` in a set of
`F` (hypothesis `hf`). Then the map `1 ⊗ f` sends `Bmax ⊗ T` into the span of the periods of `ρ'`
fixed along `F`. -/
lemma IsAdmissible.periodTensorMap_mem_span_fixedPeriods (h_adm : IsAdmissible ρ F)
    {f : T →ₗ[ℤ_[p]] T'} (hf : ∀ᶠ g : Γ in F, ∀ x : T, f (ρ g x) = ρ' g (f x))
    (x : Bmax ⊗[ℤ_[p]] T) :
    periodTensorMap Bmax Bmax f x ∈ span Bmax (fixedPeriods ρ' Bmax F) := by
  -- `x` is in the span of the periods of `ρ`, which `1 ⊗ f` maps to periods of `ρ'`
  have hx : x ∈ span Bmax (fixedPeriods ρ Bmax F) := eq_top_iff'.mp h_adm x
  exact mapsTo_span (fun y hy ↦ fixedPeriods.periodTensorMap_mem hf hy) hx

/-! ### Pull-back and the filter of elements near 1 -/

/-- Let `φ : Γ' →* Γ` be such that `toGp ∘ φ` has open image (`h_open`), which makes `Γ'` a group
over `Gp p`. Here a representation is admissible along a filter when the elements of `Bmax ⊗ T`
fixed by `j(g) ⊗ ρ(g)` for almost all `g` span `Bmax ⊗ T` over `Bmax`, where `j` is the map to
`Gp p` (`toGp` for `Γ`, `toGp ∘ φ` for `Γ'`). The pull-back `ρ ∘ φ` is admissible along a filter `F`
on `Γ'` if and only if `ρ` is admissible along the image filter `F.map φ`. -/
lemma isAdmissible_comp_iff (h_open : Fact (IsOpen ((𝒥.toGp.comp φ).range : Set (Gp p))))
    {F : Filter Γ'} :
    IsAdmissible (𝒥 := ⟨toGp.comp φ, h_open⟩) (ρ.comp φ) F ↔ IsAdmissible ρ (F.map φ) := Iff.rfl

/-- Let `toGp : Γ →* Gp p` be injective and let `φ : Γ' →* Γ` be such that `toGp ∘ φ` has open image
in `Gp p`. Then `φ` carries the filter `nearOne Γ'`, taken for `toGp ∘ φ`, to `nearOne Γ`. -/
lemma map_nearOne (h_inj : Injective 𝒥.toGp)
    (h_open : Fact (IsOpen ((𝒥.toGp.comp φ).range : Set (Gp p)))) :
    (nearOne Γ' (𝒥 := ⟨toGp.comp φ, h_open⟩)).map φ = nearOne Γ := by
  -- The left side pushed forward along `toGp` is the neighbourhood filter of `1`, as the image of
  -- `toGp ∘ φ` is open; pull it back along the injective map `toGp`.
  have h_push : ((nearOne Γ' (𝒥 := ⟨toGp.comp φ, h_open⟩)).map φ).map 𝒥.toGp = nhds 1 :=
    map_comap_of_mem (h_open.out.mem_nhds (one_mem (𝒥.toGp.comp φ).range))
  -- `nearOne.eq_1 Γ` unfolds `nearOne` on the right side only
  rw [nearOne.eq_1 Γ, ← h_push, comap_map h_inj]

end Admissible

/-!
## The action on B ⊗ T in the coordinates of a basis of T

* `New.Period.coordAction`: apply `toGp g` to each coordinate, then multiply by the matrix of `ρ g`.
-/

section PeriodCoordinates

open _root_.Algebra _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.LinearMap

variable {p : ℕ} [ThePrime p]
  {Γ ι B R T : Type _} [Group Γ] [Fintype ι] [DecidableEq ι] [OverGp Γ p] [CommRing B]
  [Algebra ℤ_[p] B] [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B] [CommRing R]
  [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
  (ρ : Representation R Γ T) (e : Basis ι ℤ_[p] T)

/-- For a `ℤ_[p]`-algebra `B` with an action of `Gp p` and a finite `ℤ_[p]`-basis `e` of `T`, the
map `b ⊗ x ↦ j(g) b ⊗ ρ(g) x` on `B ⊗ T` becomes, in the coordinates given by `e`, the action
`New.Period.coordAction` built from the matrices `New.Period.repMatrix ρ e g`. -/
lemma equivFun_tensorAction (g : Γ) (y : TensorProduct ℤ_[p] B T) :
    (e.baseChange B).equivFun (tensorAction B (toGp g) (ρ g) y) =
      coordAction ρ e g ((e.baseChange B).equivFun y) := by
  ext i
  -- Expand `y` on the left in the basis `e.baseChange B` and use semilinearity of `tensorAction`.
  nth_rw 1 [← (e.baseChange B).sum_repr y, map_sum]
  simp_rw [tensorAction_smul]
  -- Coordinate `i` of both sides is `∑ c, (e.repr (ρ g (e c))) i • toGp g (y_c)`, with `y_c` the
  -- coordinates of `y`: unfold `tensorAction`, `coordAction` and the matrix.
  simp [tensorAction, coordAction, repMatrix, toMatrixAlgEquiv_apply, mulVec_eq_sum, ← smul_def]

end PeriodCoordinates

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame inertia, Frobenius on roots of unity over ℚ_p, the cyclotomic character, Weil pairs

This file studies how inertia and Frobenius elements act on roots of unity and on roots of a
uniformiser over a henselian local field, and in particular over `ℚ_p`. Over `ℚ_ℓ`, with `G_ℓ`
(`New.Gp ℓ`) its absolute Galois group, a Frobenius for `q` raises roots of unity of order prime to
`ℓ` to the `q`-th power, and inertia fixes them. For Weil pairs, degrees add under products and are
determined by the Galois element.

## Main definitions and results

* `New.Cohomology.exists_inertia_smul_eq_of_orbit_subset`,
  `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`: inertia is transitive on the roots of an
  Eisenstein polynomial, in particular on the `n`-th roots of `π`.
* `New.IsLocalGalois.tame_inertia`: the tame theorem. Characters of inertia of order prime to the
  residue characteristic are governed by the action on an `n`-th root `y` of a uniformiser `π`.
  Its three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
  `New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
  `New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.
* `New.Selmer.apply_eq_pow_of_isFrob`: a Frobenius for `q` (`New.IsFrob`) raises a root of unity of
  order prime to `ℓ` to the `q`-th power.
* `New.Selmer.exists_inertia_cyclotomicGp_eq`: every natural number prime to `p` is a value of the
  `p`-adic cyclotomic character on inertia. Inertia permutes the primitive `p ^ (k + 1)`-th roots of
  unity transitively, and `New.Selmer.exists_cyclotomicGp_eq_of_isClosed` passes to the limit by
  compactness.
* `New.Period.IsWeilPair.eq_pow_of_isFrob`: for a homomorphism `j` from a group `Γ` to the absolute
  Galois group of `ℚ_p` and a Weil pair `(j s, m)`, the element `j s` determines `p ^ m`.

Notions from other files:
* `New.IsLocalGalois`: Γ = Gal(Ω/k), with Ω algebraically closed of characteristic 0, stabilises A,
  and A ∩ k is a discrete valuation ring with finite residue field. So k is a henselian local field.
* `New.IsUniformiser`: `π` is a uniformiser of `K` for `A`: an element of `K` lies in the maximal
  ideal of `A` exactly when its valuation is at most that of `π`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

/-!
## Tame characters of inertia and roots of a uniformiser

`A` is a valuation ring of the algebraically closed field `Ω`; `A x` means `A.valuation x`, and
`valuationVia k A π` is `A` of the image of `π` in `Ω`, and `A.valuation` is written
multiplicatively: value `1` means a unit of `A`, value below `1` the maximal ideal.
-/

/-!
## Weil pairs: products, powers and uniqueness of the degree

`New.Period.IsWeilPair s m` says that `s` in the absolute Galois group of `ℚ_p` acts on the residue
field of `ℚ̄_p` as `x ↦ x ^ (1 / p ^ m)`. The lemmas concern elements `j s`, where `j` is a
homomorphism from a group `Γ` to this Galois group.
-/

namespace New.Period.IsWeilPair

variable {p : ℕ} [ι : ThePrime p] {m m' : ℕ} {Γ : Type*} {s t : Γ} [Group Γ] {j : Γ →* Gp p}

/-- Weil pairs multiply: the degrees add. -/
lemma mul (h : IsWeilPair (j s) m) (h' : IsWeilPair (j t) m') :
    IsWeilPair (j (s * t)) (m + m') := by
  simpa [IsWeilPair, p.pow_add', h'.mul_iff] using h

/-- If `(j s, m)` is a Weil pair, then so is `(j (s ^ n), n * m)`. -/
lemma pow (h : IsWeilPair (j s) m) (n : ℕ) : IsWeilPair (j (s ^ n)) (n * m) := by
  -- A Frobenius for `p ^ m` raised to the `n`-th power is a Frobenius for `(p ^ m) ^ n`.
  rw [IsWeilPair, map_pow, ← inv_pow, mul_comm n m, pow_mul]
  exact IsFrob.pow h n

end New.Period.IsWeilPair

/-!
## Inertia and roots of unity of order prime to p

Over `ℚ_p`, inertia fixes the roots of unity of order prime to `p`
(`New.Selmer.apply_eq_self_of_mem_inertiaGroup`). For `f ≠ 0` the natural number `p ^ f - 1` is such
an order: it is nonzero (a `NeZero` instance) and prime to `p` (`New.Selmer.not_dvd_pow_sub_one`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.LongExactSequences
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
namespace GRHReadable.New.Variety.piAbFunctor end GRHReadable.New.Variety.piAbFunctor
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Long exact sequences, four and five lemmas, and Ext with disjoint unions and products

Long exact sequences of abelian groups are packaged as a structure, so that diagram chases, among
them the four and five lemmas, are proved once for all cohomology sequences. In the category
`New.Variety.AbFunctor C` of functors from `C` to abelian groups, with `New.Variety.H N F n`
denoting Ext^n(N, F), short exact sequences in either variable give long exact Ext sequences, and
comparison maps give morphisms between them.

## Main definitions and results

* `New.Variety.LongExactSeq`, `New.Variety.LongExactSeq.Hom`: the sequences and their morphisms.
* `New.Variety.LongExactSeq.Hom.four_lemma` (four lemma) and
  `New.Variety.LongExactSeq.Hom.five_lemma` (five lemma).
* `New.Variety.LongExactSeq.contravariant`, `New.Variety.LongExactSeq.covariant`: the long exact Ext
  sequences of a short exact sequence in the first and in the second variable;
  `New.Variety.Comparison.pull_hom_contravariant` and `New.Variety.Comparison.pull_hom_covariant`
  say that comparison maps give morphisms between them.
* `New.Variety.isCohomEquiv_iff_subsingleton`: in a short exact sequence 0 → X₁ → X₂ → X₃ → 0, the
  map X₁ → X₂ is an equivalence for F iff the quotient X₃ has no cohomology with values in F.
* `New.Variety.H.sigma_bijective`: the cohomology `New.Variety.H (freeAb.obj Y) F n` of a disjoint
  union `Y = New.Variety.sigma X` of set-valued functors is the product of the cohomology groups of
  the `X i`, by pull-back (`New.Variety.H.map`) along the inclusions.
* `New.Variety.H.pi_bijective`: the map Ext^n(N, ∏ F_i) → ∏ Ext^n(N, F_i) is bijective, for the
  objectwise product `New.Variety.piAbFunctor`.

Notions from other files:
* `New.Variety.IsCohomEquiv`: α: N' → N is an equivalence for F: the pull-back
  Ext^n(N,F) → Ext^n(N',F) is bijective for every n; `New.Variety.AllBijective f` says that every
  map f n is bijective.
-/

/-!
## Long exact sequences, their morphisms and their rotation

* `New.Variety.LongExactSeq.rotate`: the same sequence with a `0` put in front, so that the terms
  `C (n - 1)`, `A n`, `B n` take the three places; a statement about one place then applies to the
  other two. `New.Variety.LongExactSeq.Hom.rotate` does the same for a morphism of sequences.
-/

/-!
## Four and five lemmas and the long exact Ext sequences
-/

/-! ## Cohomology of disjoint unions -/

/-!
## Acyclic covers and Ext of products of coefficients

* `New.Variety.exists_acyclic_cover`: each `M` is a quotient of the free abelian functor on a
  disjoint union of representable functors, with surjective connecting maps in `Ext`; this allows
  dimension shifting.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.piAbFunctor _root_.GRHReadable.New.Variety.LongExactSeq _root_.Function _root_.AddCommGrpCat

variable {C : Type 1} [Category C]
  {N : AbFunctor C} {I : Type} {F : I → AbFunctor C} {M G : AbFunctor C} (β : M ⟶ G)

/-- Ext commutes with products in the coefficients: the map Ext^n(N, ∏ F_i) → ∏ Ext^n(N, F_i)
sending a class to the family of its push-forwards (`push`) along the projections π F i of the
objectwise product `piAbFunctor F` is bijective. -/
lemma H.pi_bijective (n : ℕ) :
    Bijective fun (x : H N (piAbFunctor F) n) (i : I) ↦ push N (π F i) n x := by
  -- Dimension shifting. The push-forwards are written as comparison maps along the identity
  -- functor, so that `pull_hom_contravariant` makes them morphisms of long exact Ext sequences.
  simp only [← pull_id_eq_push]
  induction n generalizing N with
  | zero =>
    -- Ext⁰ is Hom, and a map to the product is a family of maps
    have h_hom : Bijective fun (x : N ⟶ piAbFunctor F) (i : I) ↦ x ≫ π F i :=
      (Equiv.mk (fun x (i : I) ↦ x ≫ π F i) lift (fun x ↦ rfl) fun f ↦ rfl).bijective
    refine (bijective_iff_of_comm_sq (fun x ↦ funext fun i ↦ ?_)
      (mk₀_bijective N (piAbFunctor F)) (.piMap fun i ↦ mk₀_bijective N (F i))).1 h_hom
    -- pushing forward a class of degree 0 is composition with the projection
    show pull (⟨𝟭 C, π F i⟩ : Comparison (piAbFunctor F) (F i)) (𝟙 N) 0 (mk₀ x) = mk₀ (x ≫ π F i)
    simp [pull_apply, mapExactFunctor_mk₀, show (𝟭 C).whiskerLeft x = x from rfl]
  | succ n ih =>
    -- for 0 → K → ℤ[⊔ h_c] → N → 0 with onto connecting maps, degree n + 1 for N follows from
    -- degree n for the two other terms (`bijective_succ_family`, a five lemma for families)
    obtain ⟨ι, c, g, h_ses, hδ⟩ := exists_acyclic_cover N
    -- the components are push-forwards along the π F i (found by unification) followed by
    -- pull-backs along identities
    exact Hom.bijective_succ_family (fun _ ↦ pull_hom_contravariant h_ses h_ses ⟨𝟭 C, _⟩ (𝟙 _))
      ih ih (hδ _ n) fun i ↦ hδ (F i) n

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.DenseSubfunctors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.IsCohomDense end GRHReadable.New.Variety.IsCohomDense
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Dense subfunctors, Mayer–Vietoris and partitions along idempotents

This file studies the cohomology Hⁿ(Y) = Extⁿ(ℤ[Y], F) of a set-valued functor Y on a category C
with coefficients in a functor F : C → Ab, where ℤ[Y] = `New.Variety.freeAb` Y. A map is an
equivalence for F (`New.Variety.IsCohomEquiv`) if it induces bijections on all Extⁿ(-, F). A
subfunctor U of Y is dense (`New.Variety.IsCohomDense`) if, over every point h_A → Y with h_A =
Hom(A,−), the inclusion of the preimage of U is an equivalence. The Mayer–Vietoris sequence, the
calculus of dense subfunctors and closed classes of functors are used to cut functors into pieces.
When ι attaches commutative rings to objects and `New.Variety.HasPartitions ι F` holds, partitions
along idempotents are dense. Locally constant coefficients on test rings satisfy
`New.Variety.HasPartitions`.

## Main definitions and results

* `New.Variety.mayer_vietoris_shortExact`: 0 → ℤ[U ∩ V] → ℤ[U] ⊕ ℤ[V] → ℤ[U ∪ V] → 0 is short exact.
* `New.Variety.IsCohomDense.isCohomEquiv`: the inclusion of a dense subfunctor is an equivalence.
* `New.Variety.IsClosedClass.freeAb_iSup`: if a closed class contains ℤ[V] for all V in a set of
  subfunctors closed under intersection, it contains ℤ[-] of their finite unions (Mayer–Vietoris).
* `New.Variety.HasPartitions.isCohomDense_partition`: for an idempotent `e`, the maps that kill `e`
  or `1 - e` are dense.
* `New.Variety.HasPartitions.hasZariskiDescent`: Zariski descent for rings `κ` that receive an
  injective map from `ι`, when any two elements of `κ` are comparable for divisibility after a cut
  along an idempotent of `ι`.
* `New.Variety.IsCohomDense.isCohomEquiv_of_fromPreimage`: a map is an equivalence if it is one over
  a dense subfunctor.

Notions from other files:
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to ℤ[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.IsClosedClass`: a class of functors C → Ab that contains every zero functor and, for
  a short exact sequence whose first term lies in it, contains the middle term exactly when it
  contains the last.
* `New.Variety.HasPartitions`: Each idempotent e ≠ 1 of ι(A) has a `New.Variety.IsQuotientByElem`
  A → B, and ι(A) ≅ ι(B₁) × ι(B₂) via maps A → B₁, B₂ implies F(A) ≅ F(B₁) × F(B₂).

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` for sources.
-/

/-! ## Mayer–Vietoris sequence and the calculus of dense subfunctors -/

/-!
## Closed classes of functors

Properties of closed classes of functors C → Ab (`New.Variety.IsClosedClass`), used to prove a
property of ℤ[Y] for many set-valued functors Y by cutting them up.
-/

namespace New.Variety

/-!
## Relations among pull-backs from the relation locus

For finitely many maps `f i : W ⟶ Y` of set-valued functors and integers `c i`,
`New.Variety.relationLocus c f` is the subfunctor of the points `x` of `W` at which the formal sum
`∑ c i [f i x]` vanishes. If its inclusion into `W` is an equivalence for `F`, the same relation
holds among the pull-backs along the `f i` on cohomology.
-/

/-!
## Partitions along idempotents and Zariski descent

Here `ι` attaches a commutative ring to each object of `C`, and `New.Variety.HasPartitions ι F` says
that objects can be cut along idempotents and that `F` respects products of two rings.
-/

section Partitions

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Variety.IsCohomDense _root_.RingHom _root_.CategoryTheory.Limits _root_.GRHReadable.New.Variety.H

-- `hF` is not used below; the lemmas that need it take it as an argument. The variable fixes the
-- type elaborated for `elemKillingMaps`.
variable {C : Type 1} [Category C]
  {Y : C ⥤ Type 1} {ι : C ⥤ CommRingCat} {F : AbFunctor C} {A : C} (hF : HasPartitions ι F)
  (e : ι A)

/-- If `β : F ⟶ G` is bijective at every object `A` at which `Y` has a point (the hypothesis
`Y A → …` reads: if the set Y(A) is nonempty), it is bijective on the cohomology of `Y`: `H.push` is
the map Hⁿ(Y,F) → Hⁿ(Y,G) induced by β. -/
lemma H.push_bijective_of_points {G : AbFunctor C} (β : F ⟶ G)
    (hβ_bij : ∀ A : C, Y A → Bijective (β A)) (n : ℕ) :
    Bijective (push (freeAb Y) β n) := by
  rw [← pull_id_eq_push β, ← freeAb.map_id Y]
  -- over a point `y ∈ Y(A)` the pair `(y, 𝟙 A)` is universal
  refine HasUniversalPoints.isBijective (fun A y ↦ ⟨A, y, 𝟙 A, by simp,
    -- a pair `(z, f)` over `y` comes from `(y, 𝟙 A)` by `f`, and by no other map
    fun D z f hz ↦ ⟨f, ⟨hz.symm, Category.id_comp f⟩, fun g ⟨_, h_comp⟩ ↦ by simpa using h_comp⟩,
    -- on coefficients the map is `β A`
    by simpa using hβ_bij A y⟩) n

/-- Let F satisfy `New.Variety.HasPartitions` for the rings ι(A). If ι(B) is the zero ring whenever
Y(B) is non-empty, then H^n(Y,F) = 0 for all n. -/
lemma HasPartitions.eq_zero_of_zero_ring (hF : HasPartitions ι F)
    (h_zero_ring : ∀ B : C, Y B → (0 : ι B) = 1) (n : ℕ) (x : H (freeAb Y) F n) :
    x = 0 := by
  -- If the ring of `B` is zero, the diagonal of `F.obj B` is bijective, so `F.obj B` is trivial.
  have h_triv (B : C) (y : Y.obj B) : Subsingleton (F.obj B) := by
    constructor
    simpa [h_zero_ring B y, bijective_iff_existsUnique, ExistsUnique,
      subsingleton_of_zero_eq_one] using hF.bijective_prod (𝟙 B) (𝟙 B)
  -- Hence the zero map of `F` is bijective where `Y` has points, and so is injective on `H`.
  have h_zero_bij (B : C) (y : Y.obj B) : Bijective ((0 : F ⟶ F) B) :=
    have := h_triv B y
    bijective_of_subsingleton _
  exact (H.push_bijective_of_points 0 h_zero_bij n).injective (by simp [H.push])

/-- Let F satisfy `New.Variety.HasPartitions` for the rings ι(A). For an idempotent e of ι(A), the
maps out of A that kill e or kill 1 − e form a dense subfunctor of `reprBy A` for F. -/
lemma HasPartitions.isCohomDense_partition (hF : HasPartitions ι F) (e : ι A)
    (he : IsIdempotentElem e) :
    IsCohomDense F (elemKillingMaps e ⊔ elemKillingMaps (1 - e)) := by
  -- The preimage under a point `k` is the same subfunctor for the idempotent `ι.map k e`.
  suffices h_isCohomEquiv_of_idempotent : ∀ (A : C) (e : ι.obj A), IsIdempotentElem e →
      IsCohomEquiv F (freeAb.map (elemKillingMaps e ⊔ elemKillingMaps (1 - e)).ι) by
    rintro B ⟨k⟩
    rw [preimage_pointMap_elemKillingMaps_sup e k]
    exact h_isCohomEquiv_of_idempotent B _ (he.map (ι.map k).hom)
  intro A e he
  by_cases h_trivial : e = 1 ∨ e = 0
  · -- for `e = 1` or `e = 0` every map kills `e` or `1 - e`
    exact isCohomEquiv (of_top_le (by aesop))
  obtain ⟨he_ne_one, he_ne_zero⟩ := not_or.mp h_trivial
  -- The two pieces are represented by the cuts `π` and `ρ`: they give projective functors, and a
  -- section on a piece is determined by its value at the cut. Here `π` kills `e` (`π_kill`),
  -- every map that kills `e` factors uniquely through `π` (`π_univ`), `ι π` is onto (`π_surj`)
  -- and its kernel lies in `(e)` (`π_ker`); likewise `ρ` for `1 - e`.
  obtain ⟨B, π, π_kill, π_univ, π_surj, π_ker⟩ := hF.exists_quotient _ _ he he_ne_one
  obtain ⟨E, ρ, ρ_kill, ρ_univ, ρ_surj, ρ_ker⟩ :=
    hF.exists_quotient _ _ he.one_sub fun h_eq ↦ he_ne_zero (sub_eq_self.mp h_eq)
  obtain ⟨hπ_proj, hπ_rep⟩ : Projective (freeAb (elemKillingMaps e).toFunctor) ∧
      Bijective fun s : freeAb (elemKillingMaps e).toFunctor ⟶ F ↦
        s B (FreeAbelianGroup.of ⟨⟨π⟩, π_kill⟩) :=
    projective_and_eval_bijective F _
      (pointMap_bijective_of_existsUnique (elemKillingMaps e) ⟨_, π_kill⟩ π_univ)
  obtain ⟨hρ_proj, hρ_rep⟩ : Projective (freeAb (elemKillingMaps (1 - e)).toFunctor) ∧
      Bijective fun s : freeAb (elemKillingMaps (1 - e)).toFunctor ⟶ F ↦
        s E (FreeAbelianGroup.of ⟨⟨ρ⟩, ρ_kill⟩) :=
    projective_and_eval_bijective F _
      (pointMap_bijective_of_existsUnique (elemKillingMaps (1 - e)) ⟨_, ρ_kill⟩ ρ_univ)
  -- The ring of `A` is the product of the rings of `B` and `E`.
  have h_ring : Bijective fun x : ι.obj A ↦ (ι.map π x, ι.map ρ x) :=
    bijective_map_prod_map_of_idempotent e he π_kill π_surj π_ker ρ_kill ρ_surj ρ_ker
  -- Mayer–Vietoris: `0 → freeAb[U ∩ V] → freeAb[U] ⊕ freeAb[V] → freeAb[U ∪ V] → 0` for the two
  -- pieces `U`, `V`.
  obtain ⟨h_mv_comp, h_mv⟩ :=
    mayer_vietoris_shortExact (U := elemKillingMaps e) (V := elemKillingMaps (1 - e))
  -- Degree zero: test a section on the union by its values at `π` and `ρ`.
  let ev (w : freeAb.obj (elemKillingMaps e ⊔ elemKillingMaps (1 - e)).toFunctor ⟶ F) :
      F.obj B × F.obj E :=
    (w.app B (.of ⟨_, .inl π_kill⟩), w.app E (.of ⟨_, .inr ρ_kill⟩))
  have ev_inj : Injective ev := by
    intro w w' h_eq
    obtain ⟨h_π, h_ρ⟩ := Prod.ext_iff.mp h_eq
    -- the sum of the two pieces maps onto the union, and a section on a piece is read at its cut
    refine h_mv.epi_g.left_cancellation _ _
      (Limits.biprod.hom_ext' _ _ (hπ_rep.injective ?_) (hρ_rep.injective ?_))
    -- `aesop` reads `freeAb.map` of the inclusion on a generator and uses `h_π`, `h_ρ`
    · aesop
    · aesop
  -- `isBijective_reprBy_iff`: it suffices that `F A` be the sections on the union, and that the
  -- union have no cohomology in positive degrees.
  refine IsBijective.eqv
    (isBijective_reprBy_iff.mpr ⟨.of_comp_left (f := ev) ?_ ev_inj, fun n ↦ ?_⟩)
  · -- a section read at `π` and at `ρ` gives the two components of `F.map π` and `F.map ρ`
    have h_ev : ev ∘ (Comparison.id F).homOfValue (elemKillingMaps e ⊔ elemKillingMaps (1 - e)).ι =
        fun x ↦ (F.map π x, F.map ρ x) :=
      funext fun x ↦ Prod.ext (homOfValue_app ..) (homOfValue_app ..)
    rw [h_ev]
    exact hF.bijective_prod π ρ h_ring
  · -- Higher degrees: on the intersection `1 = e + (1 - e)` is killed, so it has no cohomology, and
    -- the union has the cohomology of the projective sum of the two pieces.
    have h_inter_zero : ∀ D : C,
        (elemKillingMaps e ⊓ elemKillingMaps (1 - e)).toFunctor.obj D → (0 : ι D) = 1 := by
      simp +contextual
    exact (isCohomEquiv_quotient_of_acyclic h_mv (hF.eq_zero_of_zero_ring h_inter_zero)
      _).injective.subsingleton

/-- Zariski descent. Let `F` satisfy `New.Variety.HasPartitions` for the rings `ι`: idempotents of
ι(A) cut A into two pieces, and F of A is the product of F over the pieces. Let `η : ι ⟶ κ` be a map
of ring-valued functors such that (a) each `η.app A` is injective (has trivial kernel) and (b) any
`a`, `b` in `κ.obj A` have an idempotent `e` of `ι.obj A` with `a ∣ η e * b` and
`b ∣ (1 - η e) * a`. Then every subfunctor that is Zariski-locally everything for the rings `κ` (for
each point y ∈ Y(A) and maximal ideal m of κ(A), some g ∉ m such that every map A → B inverting g
sends y into U) is dense for `F` (`New.Variety.HasZariskiDescent`): pulled back to any point, its
inclusion is an equivalence for `F`. -/
lemma HasPartitions.hasZariskiDescent (hF : HasPartitions ι F) {κ : C ⥤ CommRingCat} (η : ι ⟶ κ)
    (hη_inj : ∀ (A : C) (x : ι.obj A), η A x = 0 → x = 0)
    (h_compare : ∀ A : C, IsComparableRing (η A)) :
    HasZariskiDescent κ F := by
  intro Y U hU A y
  let U_y : Subfunctor (reprBy A) := U.preimage (pointMap y)
  -- The `a` in the ring `κ.obj A` such that `U_y` together with the maps that kill `a` is dense
  -- form an ideal, since density passes to intersections and larger subfunctors.
  have h_zero_top : ⊤ ≤ elemKillingMaps (0 : κ.obj A) ⊔ U_y := by aesop
  let I : Ideal (κ.obj A) :=
    .ofLinearComb {a | IsCohomDense F (elemKillingMaps a ⊔ U_y)} ⟨0, of_top_le h_zero_top⟩
      fun a₁ ha₁ a₂ ha₂ c₁ c₂ ↦ (ha₁.inf ha₂).mono fun _ _ ↦ by simp +contextual [or_imp]
  -- No maximal ideal `m` contains `I`: take `g ∉ m` whose inversion puts `y` into `U`, and an
  -- idempotent `e` whose image lies outside `m` and is divisible by `g`; that image is in `I`.
  have hI : I = ⊤ := by
    refine ne_top_iff_exists_maximal.not_right.mpr fun ⟨m, hm, hIm⟩ ↦ ?_
    obtain ⟨g, hg, hgU⟩ : ∃ g ∉ m, ∀ (B : C) (f : A ⟶ B), IsUnit (κ.map f g) → Y.map f y ∈ U B :=
      hU A y m hm
    obtain ⟨e, he_notMem, he, hg_dvd⟩ := exists_dvd_idempotent_of_notMem (h_compare A) hm hg
    refine he_notMem (hIm ((hF.isCohomDense_partition e he).mono ?_))
    rintro B f (hf | hf)
    · -- `f` kills `e` in `ι`, so it kills `η e` in `κ`
      exact .inl (by simpa using congrArg (η.app B) hf : κ.map f.down (η A e) = 0)
    · -- If `f` kills `1 - e` then it sends `e` to `1`, so it inverts `g`.
      refine .inr (hgU B f.down (isUnit_of_dvd_unit (map_dvd _ hg_dvd) ?_))
      simp [← η.naturality_apply, ← (sub_mem_ker_iff _).mp hf]
  -- So `elemKillingMaps 1 ⊔ U_y` is dense, and it remains to see that `U_y` is dense in it.
  have h_one : IsCohomDense F (elemKillingMaps 1 ⊔ U_y) := (eq_top_iff_one I).mp hI
  refine isCohomEquiv (h_one.trans ?_)
  rintro B ⟨f, hf | hf⟩
  · -- If `f` kills `1`, all rings under `B` are zero and both cohomology groups vanish.
    have h_zero (D : C) (x : (reprBy B).obj D) : (0 : ι.obj D) = 1 :=
      -- `f ≫ x` kills `1` in `κ`, so `η` kills `1`
      (hη_inj D 1 (by simpa using (elemKillingMaps 1).map x.down hf)).symm
    simp [IsCohomEquiv, hF.eq_zero_of_zero_ring h_zero,
      hF.eq_zero_of_zero_ring fun D x ↦ h_zero D ((Subfunctor.ι _).app D x),
      bijective_iff_existsUnique, ExistsUnique]
  · -- If `f` lies in `U_y`, the preimage of `U_y` in `reprBy B` is everything.
    exact isCohomEquiv (of_top_le fun _ g _ ↦ Subfunctor.map _ g.down hf)

end Partitions

/-! ## Pull-back along composites and equivalences over dense subfunctors -/

section DenseRestriction

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory

variable {C : Type 1} [Category C] {F : AbFunctor C} {Y : C ⥤ Type 1} {n : ℕ} {X K : C ⥤ Type 1}
  {W : Subfunctor Y}

/-- Let `W` be dense in `Y`. If `u : X ⟶ Y` restricts to an equivalence from the preimage of `W`
to `W`, then `u` is an equivalence. -/
lemma IsCohomDense.isCohomEquiv_of_fromPreimage {u : X ⟶ Y} (hd : IsCohomDense F W)
    (h : IsCohomEquiv F (freeAb.map (W.fromPreimage u))) :
    IsCohomEquiv F (freeAb.map u) := by
  -- in the square from `W.preimage u` to `Y`, the way through `W` is an equivalence by `h` and
  -- `hd`, and `W.preimage u → X` is one because density passes to preimages
  have h_via_W : IsCohomEquiv F (freeAb.map (W.fromPreimage u) ≫ freeAb.map W.ι) :=
    h.comp_iff.mpr hd.isCohomEquiv
  have h_square : IsCohomEquiv F (freeAb.map (W.preimage u).ι ≫ freeAb.map u) := by
    rwa [← Functor.map_comp, ← W.fromPreimage_ι, Functor.map_comp]
  exact (hd.preimage u).isCohomEquiv.comp_iff.mp h_square

end DenseRestriction

end New.Variety

/-!
## Locally constant coefficients on test rings

`New.Variety.hasPartitions_locConstCoeff`: test rings (`New.Variety.IsTest`) can be cut along
idempotents, and the coefficient `New.Variety.locConstCoeff Λ` of locally constant functions
`Spec A → Λ` turns a product of two rings into a product of groups.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.FilteredLimits
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Continuity of cohomology along filtered limits, via test rings and relatively affine maps

The cohomology of a set-valued functor `Y` on rings is Hⁿ(Y) = Extⁿ(ℤ[Y], F). Here ℤ[Y] is the free
abelian group functor, and h_A = Hom(A, −) is the functor represented by `A`. The question is when
Hⁿ turns a cofiltered limit of functors into a filtered colimit of groups. Cohomology is computed on
test rings, with coefficients the locally constant functions to an abelian group Λ. Test rings have
no higher cohomology, and their cohomology commutes with filtered colimits. Relatively affine maps
are maps whose pull-backs to representable functors are representable.

## Main definitions and results

* `New.Variety.ContinuousUpTo`: for a cone `c` over a cofiltered diagram `D` of set-valued functors,
  the maps colim_j Hⁿ(D j) → Hⁿ(c.pt) satisfy the first `r` conditions of
  `New.Variety.BijectiveUpTo`.
* `New.Variety.ContinuousUpTo.of_cech`: the property descends along covers, by
  `New.Variety.cech_descent_step`.
* `New.Variety.continuousUpTo_locConstCoeff`: the cohomology of test rings, with locally constant
  coefficients, commutes with filtered colimits.
* `New.Variety.Envelope.exists_natTrans_isTest_and_factors`: a functorial map θ : A → E(A) to a test
  ring through which, for A in a given family, every map to a test ring factors.
* `New.Variety.IsCohomContinuous`: continuity over X, for coefficients Λ. On a filtered inverse
  system of functors affine over X, the cohomology of the limit is the colimit of the cohomologies.
  `New.Variety.IsCohomContinuous.of_isRelAffine` passes it to functors affine over X.
* `New.Variety.IsCohomContinuous.of_hasCohomDenseImage`: continuity holds over Y if a representable
  functor h_T maps to Y by a map that is affine and has dense image.

Notions from other files:
* `New.Variety.IsTest`: A is a test ring: reduced, absolutely integrally closed, and any a, b admit
  an idempotent e with a ∣ eb and b ∣ (1 − e)a. `New.Variety.TestRing` is their category.
* `New.Variety.IsCover`: p: E → Y is a cover for F: the inclusion of the image of p in Y induces
  bijections on Ext^n(Z[−],F) for all n.
* `New.Variety.locConstCoeff`: For an abelian group Λ, the coefficient functor on test rings sending
  A to the group of locally constant functions Spec A → Λ.
* `New.Variety.BijectiveUpTo`: for maps f_n : A_n → B_n, the first r of the conditions f₀
  injective, f₀ surjective, f₁ injective, f₁ surjective, and so on.

## Relation to the literature

Known result: Descent of torsion étale cohomology along v-covers, with excision, transfer and
limits. Here cohomology is defined as Ext of presheaves on test rings. The local rings of a test
ring are valuation rings of algebraically closed fields. Descent, excision, transfer and limits are
proved from this definition, while equality with étale cohomology is neither proved nor used.
Source: Scholze, Berkovich Motives, arXiv 2412.03382 (2024), Thm 4.1 and Lemmas 4.7, 4.8 (descent
and limits from finitary functors on test rings); Bhatt, Mathew, The arc-topology, Duke Math. J. 170
(2021), Prop 5.2, Thm 5.4; Stacks project, Tag 09YQ; Scholze, Étale cohomology of diamonds,
7.15-7.16.

See also `Lib.Cohomology.ProperBaseChange.Theorem`.
-/

noncomputable section

namespace New.Variety

/-!
## The colimit condition for cohomology along cofiltered systems

* `New.Variety.IsFilteredColimit`: a cocone of abelian groups is a filtered colimit, stated on
  elements; by `New.Variety.isFilteredColimit_iff_bijective` this holds exactly when the map from
  the colimit to the vertex is bijective.
* `New.Variety.ContinuousUpTo` and `New.Variety.ContinuousUpTo.of_cech`: continuity of
  cohomology up to a level, and its descent along covers.
-/

/-!
## Acyclicity of test rings and filtered colimits of test rings

* `New.Variety.isFilteredColimit_locConstSpec`: locally constant functions on the spectrum commute
  with filtered colimits of rings.
* `New.Variety.IsAcyclicOver.of_bijective`: `q : T ⟶ testIncl ⋙ reprBy B` is acyclic over `B` if `B`
  is a test ring and `q` is bijective on points.
* `New.Variety.IsTest.filtered_colimit`: a filtered colimit of test rings is a test ring.
-/

section AcyclicTests

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.colimit _root_.CategoryTheory.Limits.Concrete _root_.Function _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.LocallyConstant _root_.PrimeSpectrum _root_.GRHReadable.New.Variety.Comparison _root_.ULift _root_.CategoryTheory.ULift _root_.CategoryTheory.IsFiltered _root_.CategoryTheory.Limits.IsFiltered

variable {Λ : Ab} {J : Type _}
  {B B' : CommRingCat} {T T' : TestRing ⥤ Type 1} (q : T ⟶ testIncl ⋙ reprBy B)
  {q' : T' ⟶ testIncl ⋙ reprBy B'} [SmallCategory J] [IsFiltered J] {L : J ⥤ CommRingCat}

variable {q}

/-- If `T` over the domain `B` and `T'` over the domain `B'` both satisfy
`New.Variety.IsAcyclicOver`, then every map `u : T' ⟶ T` induces bijections on cohomology: both have
`H⁰ = Λ` and no higher groups. No compatibility of `u` with the maps to `h_B` and `h_B'` is
needed. -/
lemma IsAcyclicOver.isCohomEquiv (hB : IsDomain B) (hB' : IsDomain B') (u : T' ⟶ T)
    (hT : IsAcyclicOver q Λ) (hT' : IsAcyclicOver q' Λ) :
    IsCohomEquiv (locConstCoeff Λ) (freeAb.map u) := by
  obtain ⟨h_inj, h_onto⟩ : Function.Injective (locConstClass (Λ := Λ) q 0) ∧
      ∀ n : ℕ, Surjective (locConstClass (Λ := Λ) q n) := hT
  obtain ⟨h_inj', h_onto'⟩ : Function.Injective (locConstClass (Λ := Λ) q' 0) ∧
      ∀ n : ℕ, Surjective (locConstClass (Λ := Λ) q' n) := hT'
  rintro (_ | n)
  · -- the spectra are connected, so the constants give all of `H⁰` on both sides
    have h_const : Bijective fun x : Λ ↦ locConstClass q 0 (.const _ x) :=
      .comp ⟨h_inj, h_onto 0⟩ (down_bijective.comp bijective_const_of_isDomain)
    have h_const' : Bijective fun x : Λ ↦ locConstClass q' 0 (.const _ x) :=
      .comp ⟨h_inj', h_onto' 0⟩ (down_bijective.comp bijective_const_of_isDomain)
    have h_sq (x : Λ) :
        H.map (locConstCoeff Λ) (freeAb.map u) 0 (locConstClass q 0 (.const _ x)) =
          locConstClass q' 0 (.const _ x) := by
      -- constants pull back to constants along any ring map
      have h_pull (c : TestRing) (y : T'.obj c) :
          (locConstSpec Λ).map (q c (u c y)).down (.const _ x) =
            (locConstSpec Λ).map (q' c y).down (.const _ x) := by
        tauto
      exact map_locConstClass h_pull 0
    exact (bijective_iff_of_comm_sq (f := id) h_sq h_const h_const').mp bijective_id
  · -- in positive degree `locConstClass` is zero and onto, so both groups vanish
    have h_triv (x : H (freeAb T) (locConstCoeff Λ) (n + 1)) : x = 0 := by
      obtain ⟨f, rfl⟩ := h_onto (n + 1) x
      simp [locConstClass]
    have h_triv' (y : H (freeAb T') (locConstCoeff Λ) (n + 1)) : y = 0 := by
      obtain ⟨f, rfl⟩ := h_onto' (n + 1) y
      simp [locConstClass]
    exact ⟨fun x₁ x₂ _ ↦ (h_triv x₁).trans (h_triv x₂).symm,
      fun y ↦ ⟨0, (map_zero _).trans (h_triv' y).symm⟩⟩

end AcyclicTests

end New.Variety

/-!
## A functorial test-ring envelope

There are too many test rings to take the product of all of them, so the maps from a given ring to
test rings are cut down to a small family.

* `New.Variety.Envelope.IsSolution`, `New.Variety.Envelope.IsSolutionClosed`: a list of equations,
  and the injective ring maps whose image holds a solution of each solvable equation with
  coefficients in the image.
* `New.Variety.Envelope.exists_isSolutionClosed`: every map B → V factors through such a subring of
  V, which is a quotient of one polynomial ring over B (its variables
  `New.Variety.Envelope.SolutionName` name solutions).
* `New.Variety.Envelope.IsSolutionClosed.isTest`: such a subring of a test ring is a test ring.
-/

/-!
## Relatively affine maps, zero loci and unit loci

Relative representability for functors from rings to sets (`New.Variety.PointFunctor`):
`New.Variety.IsRelAffine p` says that the pull-back of `p` along each point `reprBy A ⟶ Y` is
representable. This is the analogue of an affine morphism.

* It is stable under pull-back and composition (`New.Variety.IsRelAffine.baseChange`,
  `New.Variety.IsRelAffine.comp`).
* `New.Variety.unitPoints_le_range_reprMap`: for a localisation `L` of `R` at `M`, the unit locus of
  `M` lies in the image of `reprBy L`.
* `New.Variety.isRelAffine_zeroPoints`: the inclusion of a zero locus is relatively representable.
-/

/-!
## Continuity of cohomology from an affine atlas

* `New.Variety.IsCohomContinuous.isFilteredColimit_antitoneFamily`,
  `New.Variety.IsCohomContinuous.isFilteredColimit_adjoin`: the two forms used later, for a
  decreasing family of subfunctors and for base change to the finitely generated subalgebras of an
  algebra.
-/

section ContinuityAtlas

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.IsLimit _root_.CategoryTheory.Limits.colimit _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.Functor.essImage _root_.CategoryTheory.Over _root_.CategoryTheory.Comma _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.Subalgebra _root_.Algebra _root_.CategoryTheory.Algebra _root_.CategoryTheory.CostructuredArrow.CreatesConnected _root_.Types _root_.CategoryTheory.Types _root_.CategoryTheory.Limits.Types _root_.CategoryTheory.Limits.Types.FilteredColimit _root_.Preorder

namespace New.Variety

variable {X Y W : PointFunctor} (s : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false

/-! ### Continuity and its first consequences -/

variable {Λ : Ab} {R : CommRingCat} {S : CommRingCat} (s : X ⟶ reprBy R) {T : CommRingCat}
  {α : Type*} [Preorder α] {V : α → Subfunctor Y} (hV : Antitone V)

/-- If q: X → Y is relatively representable (affine) and Λ-cohomology is continuous over Y, that is,
turns filtered limits of functors affine over Y into colimits (`New.Variety.IsCohomContinuous`),
then it is continuous over X. -/
lemma IsCohomContinuous.of_isRelAffine {q : X ⟶ Y} (h : IsRelAffine q)
    (hY : IsCohomContinuous Λ Y) :
    IsCohomContinuous Λ X := by
  intro J hJ_cat hJ_filtered D c hc hD
  -- the same system, seen over `Y` through `q`, is affine over `Y`
  exact hY (c := (map q).mapCone c) hc fun j ↦ (hD j).comp h

/-- Let `q : h_T → Y` be relatively affine: its pull-back along every point h_A → Y is
representable. Suppose the image of `q` on test rings is cohomologically dense in `Y` for the
coefficient functor of locally constant functions Spec A → Λ (`HasCohomDenseImage`). Then, for every
filtered inverse system of functors affine over `Y`, the Λ-cohomology of the limit is the colimit of
the cohomologies (`New.Variety.IsCohomContinuous`). -/
lemma IsCohomContinuous.of_hasCohomDenseImage {T : CommRingCat} {q : reprBy T ⟶ Y}
    (hq_rep : IsRelAffine (X := reprBy T) (Y := Y) q)
    (hq : HasCohomDenseImage Λ q) :
    IsCohomContinuous Λ Y := by
  -- Induction on the level, for all systems `D` at once. Cover each `D j` by an affine map `p j`
  -- from the functor of a test ring. By `ContinuousUpTo.of_cech`, level `n + 1` for `D` follows
  -- from level `n + 1` for the sources and level `n` for the fibre powers of the covers.
  intro J hJ_cat hJ_filtered D c hc hD n
  have := IsFiltered.isConnected J
  induction n generalizing D with
  | zero => simp [ContinuousUpTo, BijectiveUpTo]
  | succ n ih =>
    -- the pull-back of `D j` along `q` is affine over the ring `T`, so represented by a ring `B j`
    obtain ⟨B, e⟩ : Σ B : J ⥤ CommRingCat,
        .op B ⋙ uliftCoyoneda ≅ D ⋙ pullbackOver q ⋙ forget (reprBy T) :=
      ⟨.unop _, liftFunctorCompIso _ uliftCoyoneda fun j ↦
        ⟨_, ⟨((hD j).isPullback q).isoIsPullback _ _ isPullback_fibreProd⟩⟩⟩
    -- the rings `B j` and `colimit B`, indexed by `some j` and `none`
    let R' : Option J → CommRingCat := (·.elim (colimit B) B.obj)
    -- test envelopes `θ : A → E A`: each `E A` is a test ring (`h_test`), and every map to a test
    -- ring from some `B j` or from `colimit B` factors through `θ` (`h_univ`)
    obtain ⟨E, θ, h_test, h_univ⟩ := Envelope.exists_natTrans_isTest_and_factors R'
    -- the cover `p j` is `h_{E (B j)} → h_{B j} ≅ h_T ×_Y D j → D j`; `ε` is the last projection
    let ε : pullbackOver q ⋙ forget (reprBy T) ⟶ forget Y := { app D := fibreProd.snd q D.hom }
    let p : (B ⋙ E).op ⋙ uliftCoyoneda ⟶ D ⋙ forget Y :=
      whiskerRight (NatTrans.op (B.whiskerLeft θ)) _ ≫ e.hom ≫ D.whiskerLeft ε
    have hp (j : Jᵒᵖ) : IsRelAffine (p.app j) := .comp (.map uliftCoyoneda _)
      (.comp (.of_isIso ..) (hq_rep.baseChange isPullback_fibreProd.flip))
    -- if one of these rings represents the pull-back of `D'`, its envelope has dense image in `D'`:
    -- on tests the image holds the preimage of the image of `q`
    have h_dense {D' : Over Y} (o : Option J)
        (e' : reprBy (R' o) ≅ (pullbackOver q ⋙ forget (reprBy T)).obj D') :
        HasCohomDenseImage Λ (reprMap (θ.app (R' o)) ≫ e'.hom ≫ ε.app D') := by
      refine hq.of_preimage_le (mapOnTests D'.hom) fun A y h_y ↦ ?_
      -- `y` over a point `x` of `h_T` gives the point `(x, y)` of the pull-back, which comes from
      -- a map `R' o → A`, and that map factors through `θ`
      obtain ⟨x, hx⟩ := h_y
      obtain ⟨z, hz⟩ := (e'.app _).toEquiv.surjective.comp (ULift.map_surjective.mpr (h_univ o A))
        ⟨(x, y), hx⟩
      exact ⟨z, congrArg (fun w ↦ w.val.snd) hz⟩
    -- the limit of the maps `p j`; its source is represented by the colimit of the test rings
    -- `E (B j)`, for which `continuousUpTo_locConstCoeff` gives continuity at every level
    let a : Cone (toArrowFunctor.obj (.mk p)) :=
      coneOfPreserves (toArrowFunctor.obj (.mk p)) (reprFunctor.mapCone (cocone (B ⋙ E)).op) hc
    refine .of_cech (onTests.mapArrow.mapCone a)
      (fun j ↦ (h_dense j.unop (e.app j)).isCohomEquiv) ?_
      (continuousUpTo_locConstCoeff (fun j ↦ h_test (B.obj j)) _) fun m ↦ ?_
    · -- the limit map is a cover: `colimit B` represents the pull-back of the vertex `c.pt`, and
      -- the map from its envelope factors through `a.pt.hom`
      let e' : reprBy (colimit B) ≅ ((pullbackOver q ⋙ Over.forget (reprBy T)).mapCone c).pt :=
        (isLimitOfPreserves uliftCoyoneda (isColimit B).op).conePointsIsoOfNatIso
          (isLimitOfPreserves (pullbackOver q ⋙ Over.forget (reprBy T))
            (isLimitOfReflects (Over.forget Y) hc)) e
      have h_fac :
          reprMap (θ.app (colimit B)) ≫ e'.hom ≫ ε.app c.pt = reprMap (post B E) ≫ a.pt.hom := by
        refine hc.hom_ext fun j ↦ ?_
        -- compare the projections to `D j`: both sides come down to `e` and `ε` at `j` after a map
        -- of rings `B j → E (colimit B)`, and the two ring maps agree by naturality of `θ`
        simp only [e', Category.assoc]
        have h_nat : ε.app c.pt ≫ ((Over.forget Y).mapCone c).π.app j =
            ((pullbackOver q ⋙ Over.forget (reprBy T)).mapCone c).π.app j ≫ ε.app (D.obj j) :=
          (ε.naturality (c.π.app j)).symm
        rw [h_nat, IsLimit.conePointsIsoOfNatIso_hom_comp_assoc]
        simp only [Functor.mapCone_π_app, Over.forget_map]
        -- `erw`: `reprMap` and the maps of `a` match these lemmas only after unfolding definitions
        erw [fac, ← map_comp_assoc, ← op_comp, θ.naturality, ← ι_post]
        rfl
      have h_dense_colim :
          HasCohomDenseImage Λ (reprMap (θ.app (colimit B)) ≫ e'.hom ≫ ε.app c.pt) :=
        h_dense none e'
      refine (h_dense_colim.mono ?_).isCohomEquiv
      rw [h_fac, mapOnTests, whiskerLeft_comp]
      apply range_comp_le
    · -- the induction hypothesis applies to the system of the fibre powers of the `p j`, over `Y`
      let toY : toArrowFunctor.obj (.mk p) ⋙ cechFunctor m ⟶ (const _).obj Y :=
        { app j := cech.proj (p.app j) m 0 } ≫ p ≫ { app j := (D.obj j).hom }
      refine ih (D := Over.lift _ toY) (c := raiseCone ((cechFunctor m).mapCone a)) ?_ fun j ↦ ?_
      · -- fibre powers commute with limits, pointwise
        have := isCorepresentable_cech m
        refine evaluationJointlyReflectsLimits _ fun A ↦ ?_
        let v : (CommRingCat ⥤ Type 1) ⥤ Type 1 := (evaluation _ (Type 1)).obj A
        exact isLimitOfPreserves (cech ..) (fstSndJointlyReflectLimit (c := v.mapArrow.mapCone a)
          (isLimitOfPreserves (uliftCoyoneda ⋙ v) (isColimit _).op) (isLimitOfPreserves v hc))
      · -- the projections of the fibre powers are affine, by induction on `m`
        have h_pr (k : ℕ) : IsRelAffine (cech.proj (p.app j) k 0) := by
          induction k with
          | zero => exact .of_isIso ..
          | succ k hk => exact (hk.comp (hp j)).baseChange isPullback_cech.flip
        exact (h_pr m).comp ((hp j).comp (hD j))

end New.Variety

end ContinuityAtlas

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Completion
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Adic end GRHReadable.New.Adic
namespace GRHReadable.New.Variety.CoeffAction end GRHReadable.New.Variety.CoeffAction
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Derived completeness, adic approximation of comparisons and completed base change

This file shows that comparison maps of cohomology are bijective, by reduction modulo a scalar and
successive approximation. `New.Variety.H N F n` is `Extⁿ(N, F)` in the category `AbFunctor C` of
functors `C ⥤ Ab`. `New.Variety.moduleCoeff Φ` is a module-valued functor `Φ` (`act a` is
multiplication by `a` on it, `push N q n` is the map on `Hⁿ` induced by `q`, and `a • x` on `Hⁿ` is
`push N (act a) n x`), read as such a functor of coefficients.

## Main definitions and results

* `New.Variety.IsDerivedComplete`: derived π-completeness, the bijectivity of `New.shiftDiff π` on
  sequences. It passes to powers `ι → X`, to retracts up to a power of π, to cohomology
  (`New.Variety.IsDerivedComplete.cohomology`) and, in finite rank, to base change
  (`New.Variety.IsDerivedComplete.baseChange`).
* `New.Variety.Comparison.IsBijective.of_mod`: a comparison of complete cohomology groups that is
  bijective modulo `a` is bijective.
* `New.Variety.IsCompletionBijective`, `New.Variety.moduleCompletionIso`: linear maps that are
  bijective on p-adic completions, and the p-adic completion of an algebra, as a module.
* `New.Variety.HasFlatBaseChange.isBijective_of_isReductionMod`: `Hⁿ(N, S ⊗ Θ) → Hⁿ(N, X)` is
  bijective if `S ⊗ Θ → X` is so modulo p. The cohomology of `N` must commute with flat base change.
  `W` must be a discrete valuation ring with uniformiser p, and `S` must be flat over `W`. The lemma
  also needs completeness and no p-torsion of `W`, `S` and every value of `Θ` and `X`, and finite
  rank of `Hⁿ(N, Θ)` for each n where the kernel of the map on `Hⁿ` is p-divisible.

Notions from other files:
* `New.shiftDiff`: The operator (x_j) ↦ (x_j − π x_{j+1}) on sequences in a module.
* `New.Variety.Comparison.IsBijective`: For a functor φ: C' → C, a map β: F∘φ → F' and α: N' → N∘φ,
  the map Ext^n(N, F) → Ext^n(N', F') is bijective for every n.
* `New.Variety.IsReductionMod`: The map f is surjective, and f(x) = 0 exactly when x is a multiple
  m·y of m.
* `New.Variety.HasFlatBaseChange`: a functor N to abelian groups has it if M ⊗_S Hⁿ(N, Φ) → Hⁿ(N, M
  ⊗_S Φ) is bijective for all n, all functors Φ to S-modules and all S-flat M.
* `New.Variety.Comparison.restrict`: The cohomological comparison datum along a functor φ: C' → C
  from an abelian-group-valued functor N to N∘φ, with identity coefficient map.

## Relation to the literature

Known result: Derived completeness for a principal ideal, covering Nakayama, finiteness and
completed base change. Only modules and Ext groups are treated, and completeness is defined as
bijectivity of x_n - a x_(n+1) on sequences. Base change is proved for modules of finite rank over a
discrete valuation ring, with bounded torsion shown by hand. Source: Stacks Project 091N, 091P,
0G1U, 09BA, 0CQY; B. Bhatt, Torsion completions are bounded, JPAA (2019); L. Positselski,
Contraadjusted modules, contramodules, and reduced cotorsion modules, arXiv 1605.03934.
-/

noncomputable section

section Completion

namespace New.Variety

open _root_.GRHReadable.New.Variety.CoeffAction _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.ModuleCat _root_.ULift _root_.CategoryTheory.ULift _root_.GRHReadable.New.Variety.H _root_.GRHReadable.Finset _root_.Finset _root_.Fact

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S]
  {N G : AbFunctor C} {N' G' : AbFunctor C'} {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N} {Φ : C ⥤ ModuleCat S}
  {Φ' : C' ⥤ ModuleCat S} {β : φ ⋙ Φ ⟶ Φ'} {a : S} {q : moduleCoeff Φ ⟶ G} {p : ℕ}
  {B : Type _} [CommRing B] [Algebra S B] {W : Type _} [CommRing W] {π : W}
  {X E Y F : Type*} [Algebra W S] [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E]
  [AddCommGroup Y]

/-! ### Derived completeness -/

/-- If every value of `Φ` is derived `a`-complete, so is the cohomology `Hⁿ(N, Φ)`. -/
lemma IsDerivedComplete.cohomology (h_complete : ∀ A : C, IsDerivedComplete a (Φ.obj A))
    (N : AbFunctor C) (n : ℕ) : IsDerivedComplete a (H N (moduleCoeff Φ) n) := by
  -- `shiftDiff` is induced by an endomorphism `δ` of the coefficients `∏ Φ` (product over `ℕ`).
  -- It is an isomorphism by `h_complete`, and cohomology commutes with products (`H.pi_bijective`).
  let P : AbFunctor C := piAbFunctor fun _ : ℕ ↦ moduleCoeff Φ
  let π (j : ℕ) : P ⟶ moduleCoeff Φ := piAbFunctor.π (fun _ ↦ moduleCoeff Φ) j
  let δ : P ⟶ P := piAbFunctor.lift fun j ↦ π j - π (j + 1) ≫ End.asHom (act a)
  have δ_iso : IsIso δ :=
    (isoOfAppBijective δ fun A ↦ ((h_complete A).congr moduleEquiv.symm :)).isIso_hom
  have square (x : H N P n) :
      (shiftDiff _ a fun j ↦ push N (π j) n x) = fun j ↦ push N (π j) n (push N δ n x) := by
    funext j
    -- `δ ≫ π j = π j - π (j + 1) ≫ act a`, and `push` is additive in the map of coefficients
    have h_sub : pushHom N P (moduleCoeff Φ) n (π j - π (j + 1) ≫ End.asHom (act a)) x =
        pushHom N P (moduleCoeff Φ) n (π j) x -
          pushHom N P (moduleCoeff Φ) n (π (j + 1) ≫ End.asHom (act a)) x := by
      rw [_root_.map_sub, AddMonoidHom.sub_apply]
    simp only [shiftDiff, smul_eq_push, ← push_comp, π, δ]
    exact h_sub.symm
  have push_δ : Bijective (push N δ n) := push_bijective_of_isIso δ_iso n
  have push_π : Bijective fun (x : H N P n) (j : ℕ) ↦ push N (π j) n x := pi_bijective n
  exact (Comparison.bijective_iff_of_comm_sq square push_π push_π).1 push_δ

/-! ### Reduction modulo a scalar and the adic step -/

/-! ### p-adic completion of algebras and modules -/

open _root_.AdicCompletion _root_.GRHReadable.New.Adic _root_.Submodule.Quotient _root_.LinearMap _root_.IsScalarTower _root_.LinearMap.IsScalarTower _root_.GRHReadable.New.Variety.Comparison _root_.LinearEquiv

end New.Variety

end Completion

/-! ## Comparisons with identity coefficient map as restrictions -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.EllAdicCohomology
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.HasAtlas.isChartCovered _root_.GRHReadable.New.Variety.IsChartCovered.prod _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsSeparatedFunctorTensorObjFunctorCommAlgType _root_.GRHReadable.New.Variety.instSmoothCarrierCoordRing _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# ℓ-adic cohomology with its Galois action; finiteness and bijectivity from coefficients mod ℓ

`ℓ`-adic cohomology is defined as `Ext` on test rings, with coefficients in the Witt vectors of the
locally constant `𝔽_ℓ`-valued functions on the spectrum.

* `New.Variety.ellAdicCoeff`: the coefficient `ℤ_ℓ`; `New.Variety.ellAdicPull`: pull-back on
  cohomology, over `ℚ_ℓ`.
* `New.Variety.ellAdicCohom`, `New.Variety.ellAdicCohom.galoisAction`: cohomology of the base change
  to `Ω`, and the action of `Γ`.
* `New.Variety.exists_ellAdicCoeff_modShortExact_pow`,
  `New.Variety.exists_ellAdicCoeff_modShortExact`: reduction modulo `ℓ ^ k` and `ℓ`; completeness.
* `New.Variety.finite_H_ellAdicCoeff`, `New.Variety.IsCohomEquiv.bijective_ellAdicPull`: finiteness
  and bijectivity lift from `𝔽_ℓ`.

Notions from other files:
* `New.Variety.ModShortExact`: `ModShortExact a q` says that `0 → Φ → Φ → G → 0`, formed by
  multiplication by `a` and by `q`, is short exact.
* `New.Variety.TestRing`: The category of test rings (`New.Variety.IsTest`), as a full subcategory
  of commutative rings; `New.Variety.testIncl` is its inclusion functor.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits`, `Lib.PadicComparison.Completion` and
`Lib.PadicComparison.Primitive.ComparisonTheorem` for sources.
-/

noncomputable section

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommRingCat _root_.LocallyConstant _root_.WittVector _root_.Function _root_.AddCommGrpCat _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Pi _root_.CategoryTheory.Pi

variable {ℓ : ℕ} [ThePrime ℓ] {n : ℕ} (R : CommRingCat)
  (Ω : Type) [CommRing Ω] [Algebra R Ω]
  (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]

/-! ### Definitions -/

/-! ### Comparison with finite coefficients -/

/-- Two facts on the coefficient `ℤ_ℓ`: (a) there is a map `q` to `𝔽_ℓ` with
`0 → ℤ_ℓ → ℤ_ℓ → 𝔽_ℓ → 0` exact, the first map being `ℓ`; (b) every `Ext^n(N, ℤ_ℓ)` is derived
`ℓ`-complete (`IsDerivedComplete`; `ℓ`-adic completeness implies it, and it allows solving by
successive approximation) (this does not involve `q`). -/
lemma exists_ellAdicCoeff_modShortExact :
    ∃ q : ellAdicCoeff ⟶ locConstCoeff ⟨ZMod ℓ⟩,
      ModShortExact ↑ℓ q ∧
      ∀ (N : AbFunctor TestRing) (n : ℕ), IsDerivedComplete (ℓ : ℤ_[ℓ]) (H N ellAdicCoeff n) := by
  -- `q` is the zeroth Witt coordinate; both claims are checked at each test ring.
  let C (A : TestRing) : CommAlg (ZMod ℓ) := (locConstAlg (p := ℓ)).obj (testIncl.obj A)
  refine ⟨_, modShortExact_of_isReductionMod
    (q := .mk fun _ ↦ AddCommGrpCat.ofHom constantCoeff.toAddMonoidHom) fun A ↦ ?_, ?_⟩
  · -- at a test ring `A`, the zeroth coordinate is reduction modulo `ℓ` on an `ℓ`-torsion-free ring
    obtain ⟨h_red, h_complete, -, -⟩ := isReductionMod_constantCoeff_and_isCompleteTorsionFree
      (ZMod ℓ) (C A)
    exact ⟨h_complete.regular, h_red⟩
  · -- the coefficients are `ℓ`-adically complete and `ℓ`-torsion-free at every test ring, hence
    -- derived `ℓ`-complete, and so their cohomology is derived `ℓ`-complete
    refine IsDerivedComplete.cohomology fun A ↦ ?_
    obtain ⟨-, h_complete, -, -⟩ := isReductionMod_constantCoeff_and_isCompleteTorsionFree (ZMod ℓ)
      (C A)
    exact IsCompleteTorsionFree.isDerivedComplete (B := (wittFunctor _).obj _) h_complete

/-- An equivalence for `𝔽_ℓ`-coefficients induces bijections on `ℓ`-adic cohomology. -/
lemma IsCohomEquiv.bijective_ellAdicPull {M N : AbFunctor TestRing} {α : M ⟶ N}
    (h_equiv : IsCohomEquiv (locConstCoeff ⟨ZMod ℓ⟩) α) :
    Bijective (ellAdicPull (ℓ := ℓ) n α) := by
  obtain ⟨q, h_exact, h_complete⟩ := exists_ellAdicCoeff_modShortExact (ℓ := ℓ)
  -- Bijective modulo `ℓ` and derived `ℓ`-complete on both sides, so bijective over `ℤ_ℓ`: `of_mod`
  -- applied to the identity map of coefficients.
  have hZ : IsCohomEquiv ellAdicCoeff α :=
    (h_equiv.bij.of_mod (β := 𝟙 (𝟭 _ ⋙ _)) h_exact h_exact rfl (fun m _ ↦ h_complete N m)
      (h_complete M)).eqv
  -- `ellAdicPull` is the base change of this map to `ℚ_ℓ`
  exact map_bijective (f := 1) bijective_id (hZ n)

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.PlaceSpace
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The space of places of residue fields and its properness over the base

Spaces are functors from rings to sets (`New.Variety.PointFunctor`). For `s : Z ⟶ reprBy D` and a
point `x ∈ Z(C)`, the ring map under `x` is `baseRingMap s x : D ⟶ C`. The space of places is a form
of the Riemann–Zariski space. It is used to cover a proper functor `Z` over `D`.

A place of a `D`-algebra `P` is a prime `q` of `P` together with a valuation ring of `κ(q)` over
`D`. For `α : D ⟶ P`, the ring `T = prodValuationRing α` is the product of these valuation rings.
Each `t ∈ P` is a ratio `a t / b t` in it, with `a = numerator` and `b = denominator`. The space of
places `W` of a valuative lift `z`, with `z.point ∈ Z(T)`, has as points over `C` the classes of
maps `f : T → C`. Two maps are identified if they give the same point `Z.map f z.point` of `Z(C)`
and the same ratios `(f (a t) : f (b t))`.

* `New.Variety.IsProperOver`: properness, as a closed diagonal and a valuative criterion.
* `New.Variety.ResiduePlace.placeSpace`: the space of places `W`.
* `New.Variety.ResiduePlace.exists_isLocalHom_eq_projHom_comp`: a point of `W` in a local ring comes
  from one place.
* `New.Variety.ResiduePlace.isProperOver_placeSpace`: the space of places is proper over `D`.

Notions from other files:
* `New.Variety.reprBy D`: the functor `Hom(D, −)` represented by `D`.

## Relation to the literature

Known; see `Lib.Cohomology.ProperBaseChange.Theorem` for sources.
-/

noncomputable section

open _root_.Pi _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.IsLocalRing _root_.RingHom _root_.GRHReadable.Ideal _root_.Ideal _root_.IsLocalRing.ResidueField _root_.Ideal.ResidueField _root_.GRHReadable.Set _root_.Set _root_.algebraMap

namespace New.Variety

variable {Z : CommRingCat ⥤ Type 1} {D P C C' : CommRingCat} (α : D ⟶ P) {s : Z ⟶ reprBy D}
  {F : Type} [Field.{0} F]

/-! ### Proper functors -/

namespace ResiduePlace

variable {α} (s) (f : prodValuationRing α ⟶ C) (t : P) (j : ResiduePlace α)

variable {f t s} {ξ : Z P} (z : ValuativeLift s ξ)

/-! ### The space of places and its loci -/

variable {z} {R : Type} [CommRing R] [IsLocalRing R] {q : Ideal P} [M : q.IsMaximal]
  (x : placeSpace z C)

variable (z) (J : Ideal D) (B : Subring q.ResidueField)

variable {z J B x}

/-! ### Points in local rings, and properness -/

/-- Let `z` be a valuative lift of `ξ ∈ Z(P)`. This is a point of `Z` over `prodValuationRing`, the
product of the valuation rings of all places `(q, O)`, and it agrees with `ξ` over the product of
the residue fields. Here a place is a prime `q` of `P` together with a valuation ring `O` of `κ(q)`
containing the image of `D` under `baseRingMap s ξ`. Let `R` be a local ring and `x` a point over
`R` of the space of places of `z`, that is, a class of maps `prodValuationRing → R`; then there is a
place `(q, O')` with two properties. (a) There is a local map `φ : O' → R`. (b) For every valuation
ring `O ⊆ O'` of `κ(q)` containing the image of `D`, `x` is the class of the composite
`prodValuationRing → O ⊆ O' → R` of the projection, the inclusion and `φ`. -/
lemma exists_isLocalHom_eq_projHom_comp {Z : CommRingCat ⥤ Type 1} {D P : CommRingCat}
    {s : Z ⟶ reprBy D} {ξ : Z P} {z : ValuativeLift s ξ} {R : Type} [CommRing R] [IsLocalRing R]
    (x : (placeSpace z).obj (of R)) :
    ∃ (j : ResiduePlace (baseRingMap s ξ)) (φ : j.valuationSubring →+* R),
      IsLocalHom φ ∧
      -- `x` comes from `φ` on every smaller valuation ring `O` over `D`
      ∀ (O : ValuationSubring j.prime.asIdeal.ResidueField)
        (hO : ∀ d : D, ↑(baseRingMap s ξ d) ∈ O) (h_le : O ≤ j.valuationSubring),
        x = ⟨⟦projHom ⟨j.prime, O, hO⟩ ≫ ofHom
          (φ.comp (O.inclusion j.valuationSubring h_le))⟧⟩ := by
  -- Localise the product ring at the preimage of the maximal ideal; as it is a test ring, this
  -- gives a valuation ring `U` of a field `L`. The map to `L` extends to the product of the residue
  -- fields, so on `P` it factors through an embedding `l` of one residue field; the place is the
  -- preimage of `U`.
  obtain ⟨⟨f⟩⟩ := x
  have (q : Ideal P) [q.IsPrime] : IsAlgClosed q.ResidueField := z.isAlgClosed_residueField q
  have h_test : IsTest (prodValuationRing (baseRingMap s ξ)) :=
    IsTest.pi fun _ ↦ isTest_of_preValuationRing
  obtain ⟨-, -, L, _, _, U, _, hU : IsLocalization.AtPrime U ((maximalIdeal R).comap f.hom)⟩ :=
    h_test.exists_valuationSubring_atPrime ((maximalIdeal R).comap f.hom)
  -- `f` factors through the localisation `U`, as `R` is local.
  obtain ⟨ψ, rfl⟩ : ∃ ψ : of U ⟶ of R, ofHom (algebraMap _ U) ≫ ψ = f :=
    ⟨_, hom_ext (hU.lift_comp (by simp))⟩
  -- The product of the residue fields is a localisation of `prodValuationRing` at
  -- non-zero-divisors, which stay nonzero in `L`.
  obtain ⟨G, hG⟩ : ∃ G : of (∀ j : ResiduePlace (baseRingMap s ξ), j.PlaceField) ⟶ of L,
      toFieldProd ≫ G = ofHom (algebraMap _ U) ≫ ofHom U.subtype := by
    refine ⟨_, hom_ext (IsLocalization.map_comp
      (M := .pi univ fun j ↦ nonZeroDivisors j.valuationSubring)
      fun _ _ ↦ hU.nonZeroDivisors_le_comap _ _ ?_)⟩
    simp_all [funext_iff, Submonoid.mem_pi, mem_nonZeroDivisors_iff]
  obtain ⟨q, l, hl⟩ : ∃ (q : PrimeSpectrum P) (l : of q.asIdeal.ResidueField ⟶ of L),
      ofHom (algebraMap P _) ≫ l = ofHom (algebraMap P _) ≫ G :=
        exists_algebraMap_residueField_comp_eq _
  have h_finite (d : D) : algebraMap P _ (baseRingMap s ξ d) ∈ U.comap l.hom := by
    -- the image of `baseRingMap s ξ d` in `L` is that of an element `r` of `prodValuationRing`
    let r : prodValuationRing (baseRingMap s ξ) := fun j ↦ ⟨_, j.base_mem d⟩
    have h_eq : l (algebraMap P _ (baseRingMap s ξ d)) = ((algebraMap _ U r : U) : L) :=
      (ConcreteCategory.congr_hom hl _).trans (ConcreteCategory.congr_hom hG r)
    simp [h_eq]
  refine ⟨⟨q, U.comap l.hom, h_finite⟩, ψ.hom.comp (l.hom.restrict _ U (by simp)),
    ⟨fun a ↦ not_imp_not.mp fun ha ↦ ?_⟩, fun O hO h_le ↦ ?_⟩
  · -- `ψ` is local, and `l` sends nonunits to nonunits.
    have h_nonunit : (l.hom.restrict _ U (by simp)) a ∈ maximalIdeal U := by
      simp_all [Submonoid.isUnit_iff_and]
    exact hU.map_eq_maximalIdeal.ge.trans ((maximalIdeal R).comap ψ.hom).map_comap_le h_nonunit
  -- The maps `f₀` and `f'` define the same point of `placeSpace z` over `U`; push this forward
  -- along `ψ`.
  let f₀ : prodValuationRing (baseRingMap s ξ) ⟶ of U := ofHom (algebraMap _ U)
  let f' : prodValuationRing (baseRingMap s ξ) ⟶ of U :=
    projHom ⟨q, O, hO⟩ ≫ ofHom (restrict l.hom O U h_le)
  have h_point : Z.map f₀ z.point = Z.map f' z.point := by
    refine z.isProperOver.injective_map_valuationSubring U ?_
    -- By `z.map_point_eq`, both sides over `L` are the image of `ξ`.
    have h_map : Z.map G (Z.map toFieldProd z.point) =
        Z.map (ofHom (evalRingHom PlaceField ⟨q, O, hO⟩) ≫ l) (Z.map toFieldProd z.point) := by
      rw [z.map_point_eq, ← Z.map_comp_apply, ← Z.map_comp_apply, ← hl]
      rfl
    simp_rw [← Z.map_comp_apply, hG] at h_map ⊢
    exact h_map
  have h_value (t : P) :
      f₀ (numerator t) * f' (denominator t) = f' (numerator t) * f₀ (denominator t) := by
    have h_num : toFieldProd (α := baseRingMap s ξ) (numerator t) =
        algebraMap P _ t * toFieldProd (denominator t) := rfl
    have h_G (r : prodValuationRing (baseRingMap s ξ)) : (f₀ r : L) = G (toFieldProd r) :=
      ConcreteCategory.congr_hom hG.symm r
    have h_l : G (algebraMap P _ t) = l (algebraMap P _ t) := ConcreteCategory.congr_hom hl.symm t
    -- in `L`, both `f₀` and `f'` send `numerator t` to `l t` times the image of `denominator t`
    have h₁ : (f₀ (numerator t) : L) = l (algebraMap P _ t) * (f₀ (denominator t) : L) :=
      calc (f₀ (numerator t) : L)
        _ = G (toFieldProd (numerator t)) := h_G _
        _ = G (algebraMap P _ t) * G (toFieldProd (denominator t)) := by rw [h_num, map_mul]
        _ = l (algebraMap P _ t) * (f₀ (denominator t) : L) := by rw [h_l, h_G]
    have h₂ : (f' (numerator t) : L) = l (algebraMap P _ t) * (f' (denominator t) : L) :=
      map_mul l.hom _ _
    have h_coe : (f₀ (numerator t) : L) * f' (denominator t) =
        f' (numerator t) * f₀ (denominator t) := by rw [h₁, h₂, mul_right_comm]
    exact Subtype.ext h_coe
  -- so `f₀` and `f'` have the same class, and so do their composites with `ψ`
  have h_class : (⟨⟦f₀⟧⟩ : (placeSpace z).obj (of U)) = ⟨⟦f'⟧⟩ :=
    congrArg ULift.up (Quot.sound ⟨h_point, h_value⟩)
  exact congrArg ((placeSpace z).map ψ) h_class

/-- Let `z` be a valuative lift of `ξ ∈ Z(P)`: `Z` is proper over `D`, `P` is absolutely flat, the
residue fields of `P` are algebraically closed, and the point of `z` agrees with `ξ` over the
product of the residue fields. Then the space of places of `z` is proper over `D`. -/
lemma isProperOver_placeSpace {Z : CommRingCat ⥤ Type 1} {D P : CommRingCat} {s : Z ⟶ reprBy D}
    {ξ : Z P} {z : ValuativeLift s ξ} : IsProperOver (placeSpaceMap z ≫ s) := by
  refine ⟨?_, prodValuationRing (baseRingMap s ξ), ⟨⟦𝟙 _⟧⟩, fun {K} _ _ O x hx ↦ ?_⟩
  · -- Separatedness: add the equations for equal values to the ideal that `z.isProperOver` gives.
    rintro C ⟨⟨f⟩⟩ ⟨⟨g⟩⟩
    obtain ⟨I, hI⟩ := z.isProperOver.diagonal_closed C (Z.map f z.point) (Z.map g z.point)
    refine ⟨I ⊔ ⨆ t : P,
      span {f (numerator t) * g (denominator t) - g (numerator t) * f (denominator t)},
      fun C' k ↦ ?_⟩
    -- two classes are equal iff the points and all the ratios agree
    refine ULift.up_inj.trans (Quotient.eq.trans ?_)
    simp [← hI, sub_eq_zero]
  -- Valuative criterion: `x` comes from a local map `φ : j.valuationSubring → K`, and the preimage
  -- `O'` of `O` is a valuation ring inside `j.valuationSubring` that gives the lift.
  obtain ⟨j, φ, hφ : IsLocalHom φ, hx_eq⟩ := exists_isLocalHom_eq_projHom_comp x
  let O' : Subring j.PlaceField := (O.toSubring.comap φ).map j.valuationSubring.subtype
  have h_val (y : j.PlaceField) : y ∈ O' ∨ y⁻¹ ∈ O' := by
    -- if `y ∉ j.valuationSubring`, then `y⁻¹ ∈ j.valuationSubring` and the claim for `y⁻¹` gives it
    wlog hy : y ∈ j.valuationSubring generalizing y
    · grind [j.valuationSubring.mem_or_inv_mem]
    -- If `y ∉ O'` then `φ y ≠ 0`, so `y` is a unit of `j.valuationSubring` and `φ y⁻¹ ∈ O`.
    refine or_iff_not_imp_left.mpr fun h_not ↦ ?_
    have hφ_unit : IsUnit (φ ⟨y, hy⟩) := by aesop
    obtain ⟨u, hu⟩ : IsUnit (⟨y, hy⟩ : j.valuationSubring) := hφ.map_nonunit _ hφ_unit
    have h_inv_mem : (φ u)⁻¹ ∈ O :=
      (O.mem_or_inv_mem _).resolve_left fun h_mem ↦ h_not ⟨u, h_mem, by simp [hu]⟩
    exact ⟨↑u⁻¹, by simpa using h_inv_mem, by aesop⟩
  -- `O'` lies over `D`: the value of `x` at `baseRingMap s ξ d` is both its image under `φ`
  -- (`mem_fractionGraph_projHom`) and the image of `d` under the structure map of `x`
  -- (`baseRingMap_mem_placeGraph`), which lies in `O`.
  have h_finite (d : D) : algebraMap P _ (baseRingMap s ξ d) ∈ O' := by
    have h_graph : (baseRingMap s ξ d, φ ⟨_, j.base_mem d⟩) ∈ placeGraph x := by
      rw [hx_eq _ _ le_rfl]
      exact j.mem_fractionGraph_projHom (baseRingMap s ξ d) (j.base_mem d)
    have h_value : baseRingMap (placeSpaceMap z ≫ s) x d = φ ⟨_, j.base_mem d⟩ :=
      placeGraph_unique (baseRingMap_mem_placeGraph d) h_graph
    exact ⟨⟨_, j.base_mem d⟩, by simpa [← h_value] using hx d, rfl⟩
  refine ⟨projHom ⟨_, ⟨O', h_val⟩, h_finite⟩ ≫ ofHom ((φ.comp _).codRestrict O ?_),
    (hx_eq _ _ image_val_subset).symm⟩
  -- an element of `O'` comes from an element of `j.valuationSubring` that `φ` sends into `O`
  rintro ⟨_, w, hw, rfl⟩
  exact hw

end ResiduePlace

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.ProperFunctors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
namespace GRHReadable.New.Variety.ResiduePlace end GRHReadable.New.Variety.ResiduePlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local-to-global principle, density criteria and proper functors for cohomology on test rings

This file studies the cohomology `Hⁿ(Y) = Extⁿ(ℤ[Y], F)` of set-valued functors `Y` on rings,
computed on test rings, with `F = New.Variety.locConstCoeff Λ` the locally constant `Λ`-valued
functions. Two criteria for density, for affine maps and for finitely many affine subfunctors, are
tested on points in valuation rings of algebraically closed fields.

## Main definitions and results

* `New.Variety.IsTestCohomEquiv.of_connected`: the local-to-global principle. A map
  `u : X ⟶ Y` that induces isomorphisms on cohomology (`New.Variety.IsTestCohomEquiv`) over every
  connected piece of `Y` induces them over `Y`. This needs `X` and `Y` cohomologically continuous
  (`New.Variety.IsCohomContinuous`). The pieces are loci `U a` of a zero-locus family `U` with
  `U (span {e}) ⊔ U (span {1 - e})` dense for every idempotent `e`.
* `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts`: an affine map that is onto on such points
  has dense image.
* `New.Variety.IsCohomDense.of_affine_cover`: `U` is dense if each such point lies in one of
  finitely many affine subfunctors whose points in test rings belong to `U`.
* `New.Variety.IsProperOver.hasCohomDenseImage_of_surjective`: a map of proper functors, onto on
  geometric points, has dense image (`New.Variety.IsCohomDense`) for locally constant coefficients
  `New.Variety.locConstCoeff Λ`.
* A density criterion for finitely many maps `P i : Y ⟶ Z` into a proper functor:
  `New.Variety.IsProperOver.isCohomDense_of_coincidences`. It is
  `New.Variety.IsCohomDense.of_affine_cover` for the closed loci on which prescribed pairs of the
  maps agree.
* `New.Variety.ellAdicCohom.transfer`: let `c : W ⟶ Y` be a Galois covering of proper schemes with
  finite group `Δ`. Then the `ℓ`-adic cohomology of `Y` embeds in that of `W` and reaches all
  `Δ`-invariant classes.

Notions from other files:
* `New.Variety.IsRelAffine`: The property of a map X → Y of set-valued functors on rings that its
  pull-back along every point h_A → Y is representable, of the form h_B → h_A.
* `New.Variety.IsCohomDense`: The subfunctor U of Y is dense for F: for every point h_A → Y, the
  inclusion of the preimage of U in h_A is an equivalence for F.
* `New.Variety.reprBy`: The functor h_A = Hom(A,−) represented by the object A.
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.IsProperOver`: The functor Z on rings is proper over D: its diagonal is closed, and
  it satisfies a valuative criterion for valuation rings of algebraically closed fields.
* `New.Variety.locConstCoeff`: For an abelian group Λ, the coefficient functor on test rings sending
  A to the group of locally constant functions Spec A → Λ.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.Cohomology.ProperBaseChange.Theorem` for
sources.
-/

/-!
## Zorn's lemma, Mayer–Vietoris and reduction to connected pieces

The local-to-global principle is proved by Zorn's lemma over the ideals of a ring `R` and by
Mayer–Vietoris for subfunctors `U, V ≤ W` of a set-valued functor `Y` with `U ⊔ V` dense in `W`.
Here `U.whisker testIncl` is `U` restricted to test rings, `homOfLe h` is the inclusion map given
by `h : U ≤ W`, and `TestCohomology.map Λ f n` is the pull-back `Hⁿ(W) → Hⁿ(U)` along `f`.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.LongExactSeq

variable {Λ : Ab.{0}} {R : Type} [CommRing R] {X Y : PointFunctor} {U V W : Subfunctor Y}

/-- On test rings, let `U ⊔ V ≤ W` (this is `h_le`), and let `U ⊔ V`, seen as a subfunctor of `W`,
be dense in `W` for the locally constant `Λ`-valued coefficients. Then the inclusion `U ⊔ V → W`
induces isomorphisms `Hⁿ(W) → Hⁿ(U ⊔ V)` in every degree. -/
lemma TestCohomology.isCohomEquiv_sup_of_isCohomDense
    (h_dense : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage W.ι).whisker testIncl))
    (h_le : U.whisker testIncl ⊔ V.whisker testIncl ≤ W.whisker testIncl) :
    IsCohomEquiv (locConstCoeff Λ) (freeAb.map (homOfLe h_le)) := by
  have h_range : Subfunctor.range (homOfLe h_le) = ((U ⊔ V).preimage W.ι).whisker testIncl := by
    aesop (add simp [homOfLe, toFunctor])
  exact (isCohomEquiv_iff_range h_range).2 h_dense.isCohomEquiv

/-- The restriction `Hⁿ(W) → Hⁿ(U) × Hⁿ(V)` on test rings is the restriction to `U ⊔ V`, followed by
the pull-back along `ℤ[U] ⊞ ℤ[V] → ℤ[U ⊔ V]` and the splitting of the cohomology of the sum. -/
lemma TestCohomology.prod_map_homOfLe_eq_comp (hUW : U ≤ W) (hVW : V ≤ W)
    (h_le : U.whisker testIncl ⊔ V.whisker testIncl ≤ W.whisker testIncl) (n : ℕ) :
    ⇑((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n)) =
      biprodAddEquiv ∘
        H.map (locConstCoeff Λ) (Limits.biprod.desc (freeAb.map (homOfLe le_sup_left))
          (freeAb.map (homOfLe le_sup_right))) n ∘
        H.map (locConstCoeff Λ) (freeAb.map (homOfLe h_le)) n := by
  symm
  funext x
  simp [biprodAddEquiv, H.map, ← Functor.map_comp]
  rfl

/-- Mayer–Vietoris for subfunctors `U, V ≤ W` of `Y` with `U ⊔ V` dense in `W`, on test rings with
locally constant `Λ`-valued coefficients: if `U ⊓ V` has points only over the zero ring, then the
restriction `Hⁿ(W) → Hⁿ(U) × Hⁿ(V)` is bijective. -/
lemma TestCohomology.mayer_vietoris_bijective (hUW : U ≤ W) (hVW : V ≤ W)
    (h_dense : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage W.ι).whisker testIncl)) (n : ℕ)
    (h_zero : ∀ B : CommRingCat, (U ⊓ V).toFunctor.obj B → (0 : B) = 1) :
    Bijective ((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n)) := by
  have h_le : U.whisker testIncl ⊔ V.whisker testIncl ≤ W.whisker testIncl :=
    sup_le (fun A ↦ hUW (testIncl.obj A)) fun A ↦ hVW (testIncl.obj A)
  -- the short exact sequence `0 → ℤ[U ⊓ V] → ℤ[U] ⊞ ℤ[V] → ℤ[U ⊔ V] → 0` on test rings
  obtain ⟨w, h_exact⟩ :=
    mayer_vietoris_shortExact (U := U.whisker testIncl) (V := V.whisker testIncl)
  -- `U ⊓ V` is acyclic, so `U ⊔ V` has the cohomology of the middle term `ℤ[U] ⊞ ℤ[V]`
  have h_acyclic (m : ℕ)
      (x : H (freeAb.obj (U.whisker testIncl ⊓ V.whisker testIncl).toFunctor) (locConstCoeff Λ) m) :
      x = 0 :=
    hasPartitions_locConstCoeff.eq_zero_of_zero_ring (fun (A : TestRing) ↦ h_zero A.obj) m x
  rw [prod_map_homOfLe_eq_comp hUW hVW h_le]
  exact biprodAddEquiv.bijective.comp ((isCohomEquiv_quotient_of_acyclic h_exact h_acyclic n).comp
    (isCohomEquiv_sup_of_isCohomDense h_dense h_le n))

/-- Mayer–Vietoris for the two pieces that an element `e` cuts out of a zero locus `U a`, pulled
back along `p : Z ⟶ Y`. If `U (e) ⊔ U (1 - e)` is dense in `Y` on test rings, then the restriction
`Hⁿ(U a) → Hⁿ(U (a ⊔ (e))) × Hⁿ(U (a ⊔ (1 - e)))` of the preimages is bijective: the union of the
two pieces is dense in `U a`, and they meet only over the zero ring. -/
lemma bijective_prod_map_sup_span_of_isCohomDense {U : Ideal R → Subfunctor Y}
    (hU : IsZeroLocusFamily U) {e : R}
    (h_dense : IsCohomDense (locConstCoeff Λ) ((U (span {e}) ⊔ U (span {1 - e})).whisker testIncl))
    {Z : PointFunctor} (p : Z ⟶ Y) (a : Ideal R) (n : ℕ) :
    Bijective
      ((TestCohomology.map Λ
          (homOfLe (hU.antitone_preimage p (le_sup_left : a ≤ a ⊔ span {e}))) n).prod
        (TestCohomology.map Λ
          (homOfLe (hU.antitone_preimage p (le_sup_left : a ≤ a ⊔ span {1 - e}))) n)) := by
  refine TestCohomology.mayer_vietoris_bijective _ _ ?_ n ?_
  · -- a point over `U a` and over `U (e)` or `U (1 - e)` lies over one of the two pieces
    refine h_dense.of_preimage_le (mapOnTests (Subfunctor.ι _ ≫ p)) fun A z hz ↦ ?_
    exact hz.imp (fun hz_e ↦ hU.mem_sup_iff.mpr ⟨z.property, hz_e⟩)
      fun hz_e' ↦ hU.mem_sup_iff.mpr ⟨z.property, hz_e'⟩
  · -- the two pieces meet only over the zero ring
    rintro B ⟨z, hz_e, hz_e'⟩
    have h_subsingleton : Subsingleton B := hU.subsingleton_of_mem_span_of_mem_span_one_sub
      (hU.mem_sup_iff.mp hz_e).right (hU.mem_sup_iff.mp hz_e').right
    exact Subsingleton.elim 0 1

/-- Over a zero locus `U a`, either the pull-back `Hⁿ(U a) → Hⁿ(u⁻¹(U a))` along `u : X ⟶ Y` is
bijective, or an idempotent `e` splits `a`: neither `e` nor `1 - e` lies in `a`. The first case
holds for `a = ⊤`, where both groups vanish, and, by `h_conn`, for proper `a` that no idempotent
splits. -/
lemma bijective_map_fromPreimage_or_exists_isIdempotentElem {U : Ideal R → Subfunctor Y}
    (hU : IsZeroLocusFamily U) (u : X ⟶ Y)
    (h_conn : ∀ a : Ideal R, a ≠ ⊤ → (∀ e : R, IsIdempotentElem e → e ∈ a ∨ 1 - e ∈ a) →
      IsTestCohomEquiv Λ (fromPreimage (U a) u))
    (a : Ideal R) (n : ℕ) :
    Bijective (TestCohomology.map Λ (fromPreimage (U a) u) n) ∨
      ∃ e : R, IsIdempotentElem e ∧ e ∉ a ∧ 1 - e ∉ a := by
  refine or_iff_not_imp_right.mpr fun h_no_split ↦ ?_
  obtain rfl | ha := eq_or_ne a ⊤
  · -- all points of `U ⊤` and of its preimages lie over the zero ring, so both groups vanish
    have h_vanish {Z : PointFunctor} (p : Z ⟶ Y)
        (x : H (freeAb.obj (testIncl ⋙ ((U ⊤).preimage p).toFunctor)) (locConstCoeff Λ) n) :
        x = 0 := by
      refine hasPartitions_locConstCoeff.eq_zero_of_zero_ring (fun B z ↦ ?_) n x
      exact (hU.subsingleton_of_mem_top z.property).elim 0 1
    -- the preimage of `U ⊤` along `𝟙 Y` is `U ⊤` itself
    exact ⟨fun x y _ ↦ (h_vanish (𝟙 Y) x).trans (h_vanish (𝟙 Y) y).symm,
      fun y ↦ ⟨0, (h_vanish u _).trans (h_vanish u y).symm⟩⟩
  · -- `a` is proper and no idempotent splits it
    refine h_conn a ha (fun e he ↦ ?_) n
    by_contra h_not
    exact h_no_split ⟨e, he, not_or.mp h_not⟩

/-- Local-to-global principle. Let `X`, `Y` have continuous cohomology with coefficients `Λ`
(`IsCohomContinuous`), and let the `U a ⊆ Y`, `a` an ideal of `R`, be zero loci
(`IsZeroLocusFamily`). Assume that for every idempotent `e`, `U (e) ⊔ U (1 - e)` is dense for
locally constant `Λ`-coefficients (`IsCohomDense`): for each point `h_A → Y` with `A` a test ring
(`testIncl`), the inclusion of its preimage in `h_A` is a cohomology equivalence. If `u : X ⟶ Y`
induces isomorphisms on cohomology (`IsTestCohomEquiv`) over `U a` for each proper ideal `a`
containing `e` or `1 - e` for every idempotent `e` (each connected piece), then so does `u`. -/
lemma IsTestCohomEquiv.of_connected (hX : IsCohomContinuous Λ X)
    (hY : IsCohomContinuous Λ Y) (u : X ⟶ Y) {U : Ideal R → Subfunctor Y} (hU : IsZeroLocusFamily U)
    (h_dense : ∀ e : R, IsIdempotentElem e →
      IsCohomDense (locConstCoeff Λ) ((U (span {e}) ⊔ U (span {1 - e})).whisker testIncl))
    (h_conn : ∀ a : Ideal R, a ≠ ⊤ → (∀ e : R, IsIdempotentElem e → e ∈ a ∨ 1 - e ∈ a) →
      IsTestCohomEquiv Λ (fromPreimage (U a) u)) :
    IsTestCohomEquiv Λ u := by
  -- By Zorn's lemma, using continuity along chains, it is enough to prove bijectivity over `U a`
  -- from bijectivity over all `U b`, `a < b`. If `a` is not connected, an idempotent `e` splits
  -- `U a` into `U (a + (e))` and `U (a + (1 - e))`.
  -- First replace `Y` by `U ⊥`, which is all of `Y`.
  have h_bot : IsCohomDense (locConstCoeff Λ) ((U ⊥).whisker testIncl) :=
    .of_top_le fun A y _ ↦ hU.mem_bot
  refine h_bot.isCohomEquiv_of_fromPreimage fun n ↦ ?_
  -- `G a = Hⁿ(U a)` and `K a = Hⁿ(u⁻¹(U a))`, with restriction maps, and `π a : G a → K a` is the
  -- pull-back along `u`; the goal is that `π ⊥` is bijective.
  let G : Ideal R ⥤ AddCommGrpCat := TestCohomology.antitoneFamily hU.antitone Λ n
  let K : Ideal R ⥤ AddCommGrpCat := TestCohomology.antitoneFamily (hU.antitone_preimage u) Λ n
  let π (a : Ideal R) : G.obj a →+ K.obj a := TestCohomology.map Λ (fromPreimage (U a) u) n
  show Bijective (π ⊥)
  have h_nat {a b : Ideal R} (f : a ⟶ b) (x : G.obj a) : K.map f (π a x) = π b (G.map f x) :=
    -- both sides are the pull-back along the composite `u⁻¹(U b) → U a`
    calc K.map f (π a x)
      _ = TestCohomology.map Λ
            (homOfLe (hU.antitone_preimage u f.le) ≫ fromPreimage (U a) u) n x :=
        (TestCohomology.map_comp ..).symm
      _ = TestCohomology.map Λ (fromPreimage (U b) u ≫ homOfLe (hU.antitone f.le)) n x := rfl
      _ = π b (G.map f x) := TestCohomology.map_comp ..
  -- For directed `c`, the vertex is `sSup c`: `U (sSup c)` contains the intersection of the
  -- `U a`, so continuity makes the cohomology over it the colimit.
  have h_colim : ∀ {c : Set (Ideal R)} [IsDirectedOrder c] [Nonempty c],
      ∃ t : Limits.Cocone (Subtype.mono_coe fun a : Ideal R ↦ a ∈ c).functor,
        IsFilteredColimit (G.mapCocone t) ∧ IsFilteredColimit (K.mapCocone t) := by
    intro c hc_directed hc_nonempty
    have h_inter {A : CommRingCat} {y : Y.obj A} (hy : ∀ j : c, y ∈ (U j).obj A) :
        y ∈ (U (sSup c)).obj A := by
      simpa [hU.mem_sSup_iff] using hy
    exact ⟨⟨sSup c, { app a := homOfLE (le_sSup a.property) }⟩,
      hY.isFilteredColimit_antitoneFamily hU.antitone hU.isRelAffine h_inter,
      hX.isFilteredColimit_antitoneFamily (hU.antitone_preimage u)
        (fun a ↦ (hU.isRelAffine a).preimage u) h_inter⟩
  constructor
  · refine injective_of_isFilteredColimit_of_map_eq_zero h_nat h_colim (fun a x hx h_later ↦ ?_) ⊥
    obtain h_bij | ⟨e, he_idem, he_notMem, he'_notMem⟩ :=
      bijective_map_fromPreimage_or_exists_isIdempotentElem hU u h_conn a n
    · exact (map_eq_zero_iff (π a) h_bij.injective).mp hx
    · -- `x` dies on both pieces, whose ideals are strictly larger than `a`; the preimage of
      -- `U a` along `𝟙 Y` is `U a` itself
      have h_lt_e : a < a ⊔ span {e} := by simpa using he_notMem
      have h_lt_e' : a < a ⊔ span {1 - e} := by simpa using he'_notMem
      have h_restrict_zero : (G.map h_lt_e.le.hom x, G.map h_lt_e'.le.hom x) = 0 :=
        Prod.ext (h_later _ h_lt_e) (h_later _ h_lt_e')
      exact (map_eq_zero_iff _
        (bijective_prod_map_sup_span_of_isCohomDense hU (h_dense e he_idem) (𝟙 Y) a n).injective
        (x := x)).mp h_restrict_zero
  · refine surjective_of_isFilteredColimit_of_exists_lift h_nat h_colim (fun a y h_later ↦ ?_) ⊥
    obtain h_bij | ⟨e, he_idem, he_notMem, he'_notMem⟩ :=
      bijective_map_fromPreimage_or_exists_isIdempotentElem hU u h_conn a n
    · exact h_bij.surjective y
    · -- Lift the restrictions of `y` to the two pieces, glue the lifts on `U a`, and compare the
      -- image of the glued class with `y` on the pieces.
      have h_lt_e : a < a ⊔ span {e} := by simpa using he_notMem
      have h_lt_e' : a < a ⊔ span {1 - e} := by simpa using he'_notMem
      obtain ⟨x₁, hx₁⟩ : ∃ x₁ : G.obj (a ⊔ span {e}), π _ x₁ = K.map h_lt_e.le.hom y :=
        h_later _ h_lt_e
      obtain ⟨x₂, hx₂⟩ : ∃ x₂ : G.obj (a ⊔ span {1 - e}), π _ x₂ = K.map h_lt_e'.le.hom y :=
        h_later _ h_lt_e'
      obtain ⟨x, hx⟩ : ∃ x : G.obj a, (G.map h_lt_e.le.hom x, G.map h_lt_e'.le.hom x) = (x₁, x₂) :=
        (bijective_prod_map_sup_span_of_isCohomDense hU (h_dense e he_idem) (𝟙 Y) a n).surjective
          (x₁, x₂)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      refine ⟨x,
        (bijective_prod_map_sup_span_of_isCohomDense hU (h_dense e he_idem) u a n).injective ?_⟩
      exact Prod.ext ((h_nat le_sup_left.hom x).trans hx₁) ((h_nat le_sup_left.hom x).trans hx₂)

end New.Variety

/-!
## Density criteria tested on points in valuation rings

Each local ring of a test ring is a valuation ring of an algebraically closed field
(`New.Variety.IsTest.exists_valuationSubring_atPrime`). This is why it suffices to test the
criteria on points in such valuation rings.
-/

section ValuativeDensity

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.Function _root_.Pi _root_.CategoryTheory.Pi _root_.RingHom

namespace New.Variety

/-- Let `p : X ⟶ Y` be a map of functors on rings that is relatively representable (`IsRelAffine`:
its pull-back along every point `reprBy A ⟶ Y` is representable). Suppose that `p` is onto on
`O`-points for every valuation subring `O` of every algebraically closed field. Then the image of
`p`, restricted to test rings, is cohomologically dense in `Y` (`HasCohomDenseImage`) for the
coefficients sending `A` to the locally constant functions `Spec A → Λ`: over every point
`reprBy A ⟶ Y`, the inclusion of the preimage of the image into `reprBy A` is an equivalence for
these coefficients. -/
lemma IsRelAffine.hasCohomDenseImage_of_lifts {X Y : PointFunctor} {p : X ⟶ Y} {Λ : Ab}
    (hp : IsRelAffine p)
    (h_lift : ∀ {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K),
      Surjective (p.app (of O))) :
    HasCohomDenseImage Λ p := by
  -- Let `U` be the preimage in `reprBy A.obj` of the image of `p`. By
  -- `IsTestCohomEquiv.of_connected` it is enough to compare `U` and `reprBy A.obj`
  -- over the zero locus of a proper ideal `J` that contains `e` or `1 - e` for every idempotent
  -- `e`. There every point factors through a local ring of `A`, a valuation ring, over which `p`
  -- is onto.
  intro A y
  let U : Subfunctor (reprBy A.obj) := (range p).preimage (pointMap y)
  -- The functor that `A` represents on test rings is the restriction of `reprBy A.obj`, so it
  -- suffices that `U` and `reprBy A.obj` have the same cohomology on test rings.
  suffices h_eqv : IsTestCohomEquiv Λ U.ι from
    ((Comparison.isBijective_congr (p' := fromPreimage (U.whisker _) _) rfl
        (.of_bijective (pointMap_id_bijective_of_fullyFaithful testIncl A))
      (.of_bijective fun B ↦ (pointMap_id_bijective_of_fullyFaithful testIncl A B).restrictPreimage
        _)).mp h_eqv.bij).eqv
  -- The pull-back of `p` along `y` is a map `reprFunctor.map π` of representable functors with
  -- image `U`: an atlas of `U`, which makes cohomology continuous over `U`.
  have h_cont : IsCohomContinuous Λ U.toFunctor := by
    obtain ⟨⟨T⟩, π, p', h_pb⟩ := hp (pointMap y)
    have h_range : range (𝟙 _ ≫ reprFunctor.map π) ≤ U := by
      rintro B _ ⟨x, rfl⟩
      -- the square `h_pb` commutes at `x`, so `p' x` lies over the image of `x`
      exact ⟨p'.app B x, congr($h_pb.w.1 _ x)⟩
    obtain ⟨-, h_glue⟩ := isPullback_iff.mp h_pb
    refine .of_hasCohomDenseImage
      ((hp.baseChange h_pb).baseChange (.of_horiz_isIso_mono ⟨(U.lift_ι _ h_range).symm⟩))
      (.of_top_le fun _ ⟨_, _, e⟩ _ ↦ ?_)
    -- the point of the pull-back over the pair that `e` glues is a preimage
    exact (h_glue _ _ _ e).imp fun t ⟨⟨h_val, _⟩, _⟩ ↦ Subtype.ext h_val
  refine IsTestCohomEquiv.of_connected h_cont
    (.of_hasCohomDenseImage (IsRelAffine.id_mem _) (.of_top_le fun _ x _ ↦ ⟨x, rfl⟩))
    U.ι (isZeroLocusFamily_zeroPoints (𝟙 (reprBy A.obj))) (fun e he ↦ ?_) fun J hJ h_conn ↦ ?_
  · -- The points that kill `e` or `1 - e` are dense.
    exact .of_preimage_le (hasPartitions_locConstCoeff.isCohomDense_partition _ he)
      (by exact {app _ := ↾fun x ↦ ⟨⟨x.1⟩⟩}) fun _ _ ↦
      .imp (span_singleton_le_iff_mem (ker _)).mpr (span_singleton_le_iff_mem (ker _)).mpr
  · -- The local ring of `A` at a maximal ideal `q ⊇ J` is a valuation ring `O`. We show that every
    -- point `f` that kills `J` lies in `U`, so that the inclusion is bijective on points.
    obtain ⟨q, hq, hJq⟩ := J.exists_le_maximal hJ
    obtain ⟨-, -, K, _, _, O, _, hO⟩ := A.property.exists_valuationSubring_atPrime q
    refine .of_bijective fun B ↦ ⟨fun x₁ x₂ h_eq ↦ Subtype.ext (Subtype.ext congr($h_eq.1)),
      fun ⟨f, hf⟩ ↦ ?_⟩
    -- An element `b ∉ q` divides an idempotent `e ∉ q`. Then `e ∉ J`, so `1 - e ∈ J` is killed by
    -- `f`, and `f e = 1` makes `f b` a unit.
    have h_unit : f ∈ (unitPoints (𝟙 (reprBy A.obj)) q.primeCompl).obj B.obj := by
      intro b hb
      obtain ⟨e, he_q, he, h_dvd⟩ :=
        exists_dvd_idempotent_of_notMem A.property.isComparableRing hq hb
      have h_one : baseRingMap (𝟙 _) f 1 = baseRingMap (𝟙 _) f e :=
        (sub_mem_ker_iff _).mp (hf _ ((h_conn e he).resolve_left fun h ↦ he_q (hJq h)))
      exact isUnit_of_dvd_unit (map_dvd _ h_dvd) (by simp [← h_one])
    -- So `f` factors through `O`, and the `O`-point `A → O` lies in `U` by hypothesis.
    obtain ⟨g, rfl⟩ := unitPoints_le_range_reprMap O q.primeCompl _ h_unit
    exact ⟨⟨⟨_, U.map _ (h_lift O _)⟩, hf⟩, rfl⟩

/-- Let `V i`, for `i` in a finite type `J`, be subfunctors of a functor `Y` on rings whose
inclusions are relatively representable, and let `U` be a subfunctor of the restriction
`testIncl ⋙ Y` of `Y` to test rings. Suppose that every point of `Y` in a valuation ring of an
algebraically closed field lies in some `V i` whose restriction to test rings is contained in `U`.
Then `U` is dense (`IsCohomDense`) for `locConstCoeff Λ` (`A ↦` locally constant functions
`Spec A → Λ`): for every point `reprBy A ⟶ Y` with `A` a test ring, the inclusion of the preimage of
`U` into `reprBy A` is an equivalence for these coefficients. -/
lemma IsCohomDense.of_affine_cover {Y : CommRingCat ⥤ Type 1} {Λ : Ab}
    {U : Subfunctor (testIncl ⋙ Y)} {J : Type} [Finite J] {V : J → Subfunctor Y}
    (hV_rep : ∀ i : J, IsRelAffine (V i).ι)
    (h_cover : ∀ {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) (y : Y.obj (of O)),
      ∃ i : J, (V i).whisker testIncl ≤ U ∧ y ∈ (V i).obj (of O)) :
    IsCohomDense (Y := testIncl ⋙ Y) (locConstCoeff Λ) U := by
  classical
  -- Fix a point `y` over a test ring `A`. The pull-back of `V i` along `y` is represented by a ring
  -- map `φ i : A ⟶ R i`: a map `f` out of `A` carries `y` into `V i` iff it factors through `φ i`.
  intro A y
  have h_rep (i : J) : ∃ (R : CommRingCat) (φ : A.obj ⟶ R), ∀ (B : CommRingCat) (f : A.obj ⟶ B),
      Y.map f y ∈ (V i).obj B ↔ ∃ u : R ⟶ B, φ ≫ u = f := by
    obtain ⟨h_comm, h_lift⟩ := isPullback_iff.mp ((hV_rep i).isPullback (pointMap (A := A.obj) y))
    refine ⟨_, ((hV_rep i).snd (pointMap y)).unop, fun B f ↦ ⟨fun hf ↦ ?_, ?_⟩⟩
    · obtain ⟨z, ⟨hz, -⟩, -⟩ := h_lift B ⟨f⟩ ⟨_, hf⟩ rfl
      exact ⟨z.down, congr(($hz).down)⟩
    · rintro ⟨u, rfl⟩
      exact (h_comm B ⟨u⟩).subst (Subtype.mem _)
  choose R φ hφ using h_rep
  -- Map `A` to the product of the `R i` over the pieces `V i` that lie in `U`. By `h_cover` every
  -- point in a valuation ring lifts to one factor, so `reprMap π` has dense image.
  let I : Type := {i : J // (V i).whisker testIncl ≤ U}
  let π : A.obj ⟶ of (∀ i : I, R i) := ofHom (.pi fun i ↦ (φ i).hom)
  have h_dense : HasCohomDenseImage Λ (reprMap π) := by
    refine IsRelAffine.hasCohomDenseImage_of_lifts (.map uliftCoyoneda _) fun O ⟨f⟩ ↦ ?_
    obtain ⟨i, hi_le, hi_mem⟩ := h_cover O (Y.map f y)
    obtain ⟨u, rfl⟩ := (hφ i _ f).mp hi_mem
    exact ⟨⟨ofHom (evalRingHom _ (⟨i, hi_le⟩ : I)) ≫ u⟩, rfl⟩
  -- Density is transitive (`IsCohomDense.trans`) and Zariski local (`h_zar`), so it suffices that
  -- points of this image carry `y` into `U` Zariski locally. Let `f : A ⟶ C` factor through
  -- `g : ∏ R i ⟶ C`, and let `m` be a maximal ideal of `C`.
  have h_zar : HasZariskiDescent testIncl (locConstCoeff Λ) :=
    hasPartitions_locConstCoeff.hasZariskiDescent (𝟙 _) (by simp) fun C ↦
      C.property.isComparableRing
  refine h_dense.trans (U := U.preimage (mapOnTests (pointMap y)))
    (h_zar fun C ⟨⟨f⟩, ⟨g⟩, hfg⟩ m hm_max ↦ ?_) A ⟨𝟙 _⟩
  replace hfg : π ≫ g = f := congr(($hfg).down)
  -- The idempotents `single i 1` generate the unit ideal, so the image of one of them avoids `m`.
  obtain ⟨i, hi⟩ : ∃ i : I, g.hom (single i 1) ∉ m := by
    by_contra! h_mem
    exact comap_ne_top g.hom hm_max.ne_top
      (eq_top_mono (span_le.mpr (Set.range_subset_iff.mpr h_mem)) (span_single_eq_top _))
  -- Where it is inverted, `g` factors through the factor `R i`, so `y` lands in `V i ≤ U`.
  refine ⟨_, hi, fun D ⟨l⟩ hl ↦ i.property D ((hφ i _ (f ≫ l)).mpr ?_)⟩
  have h_ker : ker (evalRingHom (fun i : I ↦ R i) i) ≤ ker (g ≫ l).hom := fun x hx ↦ by
    -- `x` with `x i = 0` is killed by `single i 1`, which becomes a unit along `g ≫ l`
    have h_single : (single i 1 : (i : I) → R i) * x = 0 := by
      simp [← single_mul_left, show x i = 0 from hx]
    exact hl.mul_right_eq_zero.mp (by simp [← map_mul, h_single])
  obtain ⟨u, hu⟩ : ∃ u : R i →+* D.obj, u.comp (evalRingHom _ i) = (g ≫ l).hom :=
    ⟨_, liftOfSurjective_comp _ (Function.surjective_eval i) ⟨_, h_ker⟩⟩
  refine ⟨ofHom u, ?_⟩
  rw [← hfg]
  -- the component of `π` at `i` is `φ i`
  exact congr(π ≫ ofHom $hu)

end New.Variety

end ValuativeDensity

/-!
## Proper functors on rings: base change, dense images, continuity

Formal properties of proper functors on rings. `New.Variety.IsProperOver s`, for `s : Z ⟶ reprBy D`,
says that equality of two points is cut out by an ideal (`diagonal_closed`), and that one point of
`Z` specialises to every geometric point whose structure map lands in a valuation ring, through that
ring (`valuative_cover`).
-/

namespace New.Variety.IsProperOver

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.CartesianMonoidalCategory _root_.CommRingCat _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Variety.ResiduePlace _root_.Pi _root_.CategoryTheory.Pi _root_.CategoryTheory.Limits _root_.CommRingCat.Limits

variable {Y Z : PointFunctor} {D T : CommRingCat.{0}} {s : Z ⟶ reprBy D} {Λ : Ab.{0}} {c : Y ⟶ Z}

/-- Let `c : Y ⟶ Z` be a map over `D`, with `Y` and `Z` proper over `D`, that is onto on points in
every algebraically closed field. Then `c` has dense image, for locally constant `Λ`-valued
coefficients. -/
lemma hasCohomDenseImage_of_surjective (h : IsProperOver s) (hY : IsProperOver (c ≫ s))
    (h_surj : ∀ (k : Type) [Field k] [IsAlgClosed k], Function.Surjective (c.app (of k))) :
    HasCohomDenseImage Λ c := by
  -- Let `a` be the universal point of `Y` given by properness. Its image in `Z` is again an atlas:
  -- a point `y` of `Z` in a valuation ring lifts generically to `Y`, that lift comes from `a`, and
  -- `Z` is separated. The atlas has dense image and factors through `c`.
  obtain ⟨T, a, ha⟩ := hY.valuative_cover
  have h_dense : HasCohomDenseImage Λ (pointMap (c.app T a)) := by
    refine (h.isRelAffine_pointMap _).hasCohomDenseImage_of_lifts fun {K} _ _ O y ↦ ?_
    obtain ⟨x, hx⟩ := h_surj K (Z.map (ofHom O.subtype) y)
    have hx_mem (d : D) : baseRingMap (c ≫ s) x d ∈ O := by
      have h_base : baseRingMap (c ≫ s) x = baseRingMap s y ≫ ofHom O.subtype :=
        calc baseRingMap (c ≫ s) x
          _ = baseRingMap s (c.app (of K) x) := rfl
          _ = baseRingMap s (Z.map (ofHom O.subtype) y) := by rw [hx]
          _ = baseRingMap s y ≫ ofHom O.subtype := baseRingMap_map ..
      simp [h_base]
    obtain ⟨u, hu⟩ := ha O x hx_mem
    have h_generic : Z.map (ofHom O.subtype) (Z.map u (c.app T a)) = Z.map (ofHom O.subtype) y := by
      rw [← hx, ← hu, NatTrans.naturality_apply, map_comp_apply]
    exact ⟨⟨u⟩, h.injective_map_valuationSubring O h_generic⟩
  exact h_dense.mono fun A _ ⟨u, hu⟩ ↦ ⟨_, (c.naturality_apply _ a).trans hu⟩

/-- Let `Z` be proper over `D` via `s`. Then there are a ring `P`, a point `ξ ∈ Z(P)` and a
valuative lift `z` of `ξ`, meaning a point of `Z` over the product of the valuation rings of all
places of `P` (a place is a prime of `P` with a valuation ring of its residue field containing the
image of `D` under `baseRingMap s ξ`) that agrees with `ξ` over the product of their residue fields.
For these, `placeSpaceMap z` has cohomologically dense image (`HasCohomDenseImage`) for the
coefficients sending `A` to the locally constant functions `Spec A → Λ`; this is the map to `Z` from
the space of places of `z`, sending the class of `f` to `f z`, and dense image means that its image,
restricted to test rings, is dense in `Z`. -/
lemma exists_valuativeLift_hasCohomDenseImage (h : IsProperOver s) :
    ∃ (P : CommRingCat) (ξ : Z.obj P) (z : ValuativeLift s ξ),
      HasCohomDenseImage Λ (placeSpaceMap z) := by
  -- With `a` the universal point of `Z`, over `T`, take for `P` the product of the algebraic
  -- closures of the residue fields of `T` and for `ξ` the image of `a`.
  obtain ⟨T, a, ha⟩ := h.valuative_cover
  let K (j : PrimeSpectrum T) : Type := AlgebraicClosure j.asIdeal.ResidueField
  let P : CommRingCat := of (∀ j, K j)
  let ξ : Z.obj P := Z.map (ofHom (algebraMap T P)) a
  have h_flat (x : ∀ j, K j) : ∃ y : ∀ j, K j, y * x * x = x := ⟨x⁻¹, funext fun _ ↦ by simp⟩
  have h_closed (q : Ideal P) [q.IsPrime] : IsAlgClosed q.ResidueField := by
    -- `P` is a test ring, so its local ring at `q` is absolutely integrally closed
    obtain ⟨h_aic, -⟩ :=
      (IsTest.pi fun _ ↦ isTest_of_preValuationRing : IsTest P).exists_valuationSubring_atPrime q
    infer_instance
  -- At each place `j` the point `ξ` comes from `a` by a map `u j` into the valuation ring.
  have h_lift (j : ResiduePlace (baseRingMap s ξ)) : ∃ u : T ⟶ of j.valuationSubring,
      Z.map (u ≫ ofHom j.valuationSubring.subtype) a = Z.map (ofHom (algebraMap T j.PlaceField))
        a := by
    have h_mem (d : D) :
        baseRingMap s (Z.map (ofHom (algebraMap T j.PlaceField)) a) d ∈ j.valuationSubring := by
      simpa [ξ, IsScalarTower.algebraMap_apply T P j.PlaceField] using j.base_mem d
    exact ha _ _ h_mem
  choose u hu using h_lift
  let z : Z.obj (prodValuationRing (baseRingMap s ξ)) := Z.map (ofHom (.pi fun j ↦ (u j).hom)) a
  have hz : Z.map toFieldProd z = Z.map (ofHom (algebraMap P _)) ξ := by
    refine h.ext_of_jointly_injective (fun j ↦ ofHom (evalRingHom _ j))
      (fun _ h_zero ↦ funext h_zero) fun j ↦ ?_
    -- at the place `j`, both sides are the image of `a` under `T ⟶ κ(j)`
    calc Z.map (ofHom (evalRingHom _ j)) (Z.map toFieldProd z)
      _ = Z.map (u j ≫ ofHom j.valuationSubring.subtype) a := by
        simp only [z, ← map_comp_apply]
        rfl
      _ = Z.map (ofHom (algebraMap T j.PlaceField)) a := hu j
      _ = Z.map (ofHom (evalRingHom _ j)) (Z.map (ofHom (algebraMap P _)) ξ) := by
        simp only [ξ, ← map_comp_apply]
        rfl
  -- By `hasCohomDenseImage_of_surjective` it is enough that every point `y` of `Z` in an
  -- algebraically closed field `L` comes from a place. It comes from a map `T → L`, which extends
  -- to `P` through the factor `K q`, where `q` is its kernel.
  refine ⟨P, ξ, ⟨z, hz, h, h_flat, h_closed⟩,
    h.hasCohomDenseImage_of_surjective isProperOver_placeSpace fun L _ _ y ↦ ?_⟩
  choose v hv using ha ⊤ y (by simp)
  choose q l hl using exists_algebraMap_residueField_comp_eq
    (v ≫ ofHom (ValuationSubring.subtype _))
  algebraize [l.hom]
  -- `k` extends the map `l` from the residue field at `q` to its algebraic closure `K q`
  let k : K q →ₐ[_] L := IsAlgClosed.lift (R := q.asIdeal.ResidueField)
  choose p m hm using
    exists_algebraMap_residueField_comp_eq (P := P) (ofHom (k.toRingHom.comp (evalRingHom K q)))
  -- The place is the kernel `p` of that extension, with the trivial valuation ring.
  let j : ResiduePlace (baseRingMap s ξ) := ⟨p, ⊤, by simp⟩
  let π : of (∀ i : ResiduePlace (baseRingMap s ξ), i.PlaceField) ⟶ of L :=
    ofHom (evalRingHom PlaceField j) ≫ m
  refine ⟨⟨⟦toFieldProd ≫ π⟧⟩, ?_⟩
  calc Z.map (toFieldProd ≫ π) z
    _ = Z.map π (Z.map (ofHom (algebraMap P _)) ξ) := by rw [map_comp_apply, hz]
    _ = y := by
      simp_rw [ξ, ← hv, ← map_comp_apply, ← hl]
      congr 3 with x
      exact congr($hm _).trans (k.commutes _)

/-- A functor of points that is proper over `D` has the continuity property `IsCohomContinuous`
for filtered limits, with locally constant `Λ`-valued coefficients. -/
lemma isCohomContinuous (h : IsProperOver s) : IsCohomContinuous Λ Z := by
  -- The universal point `a` given by properness is an atlas with dense image: a point `y` in a
  -- valuation ring comes from `a` generically, hence integrally since `Z` is separated.
  obtain ⟨T, a, ha⟩ := h.valuative_cover
  have h_dense : HasCohomDenseImage Λ (pointMap a) := by
    refine (h.isRelAffine_pointMap a).hasCohomDenseImage_of_lifts fun O y ↦ ?_
    obtain ⟨u, hu⟩ := ha O (Z.map (ofHom O.subtype) y) (by simp)
    have h_generic : Z.map (ofHom O.subtype) (Z.map u a) = Z.map (ofHom O.subtype) y := by
      rwa [← map_comp_apply]
    exact ⟨⟨u⟩, h.injective_map_valuationSubring O h_generic⟩
  exact .of_hasCohomDenseImage (h.isRelAffine_pointMap a) h_dense

end New.Variety.IsProperOver

/-! ## Density of subfunctors holding the points that keep the coincidences at a geometric point -/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory in
/-- Let `Z` be proper over `D` via `s` (`IsProperOver`: closed diagonal plus a uniform valuative
criterion), let `P i : Y ⟶ Z` be finitely many maps, and let `U` be a subfunctor of `Y` restricted
to test rings (`TestRing`, via `testIncl`). Suppose that for every point `z` of `Y` over an
algebraically closed field, `U` contains every point `x` of `Y` over a test ring that keeps the
coincidences of `z`: whenever `P i` and `P j` agree at `z` they agree at `x`. Then `U` is dense
(`IsCohomDense`) for the coefficients `locConstCoeff Λ` (A ↦ locally constant functions Spec A → Λ):
for every point h_A → Y, the inclusion of the preimage of `U` into h_A induces bijections on all
`Ext^n(−, locConstCoeff Λ)`. -/
lemma New.Variety.IsProperOver.isCohomDense_of_coincidences {Λ : Ab}
    {Y Z : CommRingCat ⥤ Type 1} {D : CommRingCat} {s : Z ⟶ reprBy D}
    (h : IsProperOver s) {U : Subfunctor (testIncl ⋙ Y)}
    {J : Type} [Finite J] (P : J → (Y ⟶ Z))
    (h_pattern :
      ∀ {k : Type} [Field k] [IsAlgClosed k] (z : Y.obj (CommRingCat.of k)) (B : TestRing)
        (x : (testIncl ⋙ Y).obj B),
        (∀ i j : J, (P i).app (CommRingCat.of k) z = (P j).app (CommRingCat.of k) z →
          (P i).app B.obj x = (P j).app B.obj x) →
        x ∈ U.obj B) :
    IsCohomDense (Y := testIncl ⋙ Y) (locConstCoeff Λ) U := by
  -- Cover `Y` by the loci `V ε` where `P i` and `P j` agree for all `j ∈ ε i`; there are finitely
  -- many patterns `ε`. By `IsCohomDense.of_affine_cover` it suffices that each `V ε` is relatively
  -- affine and that each point over a valuation ring `O` of an algebraically closed field lies in
  -- some `V ε` contained in `U`.
  let V (ε : J → Set J) : Subfunctor Y :=
    ⟨fun A ↦ {y | ∀ i, ∀ j ∈ ε i, P i A y = P j A y},
      fun f y hy i j hij ↦ by simpa using congrArg (Z.map f) (hy i j hij)⟩
  refine .of_affine_cover (V := V) (fun ε ↦ isRelAffine_ι_of_forall_map_mem_iff fun {R} y ↦ ?_)
    fun {K} _ _ O y ↦ ?_
  · -- `Z` is separated, so `V ε` is cut out by the ideals `I` of the coincidences.
    choose I hI using h.diagonal_closed
    refine ⟨⋃ (i) (j ∈ ε i), I _ (P i _ y) (P j _ y), ∅, fun B f ↦ ?_⟩
    -- by naturality, `P i` and `P j` agree at `f y` iff `f` kills the ideal of their values at `y`
    have h_pair (i j : J) : Z.map f ((P i).app R y) = Z.map f ((P j).app R y) ↔
        ∀ a ∈ I R ((P i).app R y) ((P j).app R y), f a = 0 :=
      (hI R _ _ B f).trans (SetLike.le_def.trans (by simp only [RingHom.mem_ker]))
    -- both sides say that `f` kills `I (P i y) (P j y)` whenever `j ∈ ε i`
    aesop (add simp [V, h_pair])
  · -- A point `y` over `O` has the coincidences of its generic point `z`, as points of `Z` over `O`
    -- inject into points over the field; the locus of this pattern lies in `U` by `h_pattern`.
    let z : Y.obj (CommRingCat.of K) := Y.map (CommRingCat.ofHom O.subtype) y
    refine ⟨fun i ↦ {j | P i _ z = P j _ z}, h_pattern z, fun i j hij ↦ ?_⟩
    have h_generic : Z.map (CommRingCat.ofHom O.subtype) ((P i).app _ y) =
        Z.map (CommRingCat.ofHom O.subtype) ((P j).app _ y) := by
      simpa [z, CategoryTheory.NatTrans.naturality_apply] using hij
    exact h.injective_map_valuationSubring O h_generic

/-! ## Transfer for Galois coverings -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.SubringSplitting
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Subring end GRHReadable.Subring
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Splitting absolutely integrally closed subrings with a Mayer–Vietoris sequence

This file gives a splitting step in an induction over the absolutely integrally closed subrings of
an algebraically closed field `K` that contain the image of `γ : D →+* K`. A subring `B` of this
kind that is not a valuation ring is replaced by the integral closures of `B[t]` and `B[1 / t]`,
as in the cover of a projective line by two charts. These two larger rings fit into a short exact
Mayer–Vietoris sequence of locally constant `ZMod ℓ`-valued functions on the spectra modulo `J`.

## Main definitions and results

* `New.Variety.absIntegrallyClosedSubrings`: the absolutely integrally closed subrings of `K`
  containing the image of `γ`.
* `New.Variety.absIntegrallyClosedSubrings.quotientFunctor`: the functor `B ↦ B / J B` on these
  subrings.
* `New.Variety.absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact`: the two larger
  rings and a short exact Mayer–Vietoris sequence of locally constant `ZMod ℓ`-valued functions on
  the spectra modulo `J`.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosed`: A is absolutely integrally closed: every monic polynomial
  over A of positive degree has a root in A.
* `New.ThePrime`: `ThePrime ℓ` fixes the prime `ℓ` (it extends `Fact ℓ.Prime`).
* `New.Variety.locConstSpec`: For an abelian group Λ, the functor on commutative rings sending A to
  the group of locally constant functions Spec A → Λ; it sends a ring map to pull-back along the map
  of spectra.
* `New.Variety.IsLineChartCase` (in `Lib.Cohomology.ProperBaseChange.LineCharts`): the condition on
  the chart `R[1 / a]` of a line modulo an ideal `I` of `R`.

## Relation to the literature

Known; see `Lib.Cohomology.ProperBaseChange.Theorem` for sources.
-/

section SubringSplitting

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.GRHReadable.Subring _root_.Subring _root_.Ideal.Quotient _root_.IsLocalization _root_.IsLocalization.Away _root_.PrimeSpectrum _root_.Fact _root_.LocallyConstant _root_.IsLocalRing _root_.GRHReadable.Ideal _root_.Ideal _root_.LocalSubring

variable {ℓ : ℕ} {K : Type} [ThePrime ℓ] [Field K] {S T U : Subring K}
  [h : Fact (S ≤ T)] {D : CommRingCat} (J : Ideal D) (γ : D →+* K)

attribute [local instance] GRHReadable.New.Variety.instIsIntegrallyClosedInSubtypeMemSubringOfIsAbsIntegrallyClosed
/-- The integral closure of `S[s]` in `K` contains `s`. -/
lemma mem_integralClosureAdjoin [IsAlgClosed K]
    (S : Subring K) (s : K) : s ∈ integralClosureAdjoin S s := by
  -- gives the instance `IsIntegrallyClosedIn` that `integralClosureAdjoin_le_iff` needs
  have := isAbsIntegrallyClosed_integralClosureAdjoin S s
  exact (integralClosureAdjoin_le_iff.mp le_rfl).right

end New.Variety

end SubringSplitting
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.Theorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.ResiduePlace end GRHReadable.New.Variety.ResiduePlace
namespace GRHReadable.New.Variety.absIntegrallyClosedSubrings end GRHReadable.New.Variety.absIntegrallyClosedSubrings
namespace GRHReadable.Subring end GRHReadable.Subring
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Proper base change over AIC valuation rings and its consequences for ℤ/ℓ-cohomology

Spaces are functors on rings. A space is proper over `A` (`New.Variety.IsProperOver`) if its
diagonal is cut out by ideals and a valuative criterion holds with one universal point.
`New.Variety.TestOver` A is the category of A-algebras that are test rings (absolutely integrally
closed reduced rings where any two elements are comparable for divisibility after splitting by an
idempotent; `testIncl` includes them in rings), `New.Variety.H` N F n is Extⁿ(N, F) among functors
to abelian groups, and the coefficients are ℤ/ℓ for a prime ℓ invertible in the base. The file
proves proper base change over an absolutely integrally closed local domain that is a valuation ring
and derives three consequences: injectivity of restriction to the residue fibre, invariance of
cohomology under extension of algebraically closed fields, and openness of zero sets of classes.
These results then give detection at points for coefficients that are ℤ/ℓ on the zero locus of a
family of ideals, in the form used to prove that Leray–Hirsch maps are bijective.

## Main definitions and results

* `New.Variety.IsProperOver.proper_base_change`: for `Y` proper over an absolutely integrally closed
  valuation ring `A` in which `ℓ` is invertible, the closed fibre of `Y` has the cohomology of `Y`.
* `New.Variety.IsProperOver.injective_map_residue`: over an absolutely integrally closed local
  domain that is a valuation ring, a class is determined by its restriction to the fibre over the
  residue field.
* `New.Variety.IsProperOver.isTestCohomEquiv_field_extension`: cohomology does not change under an
  extension `S → T` of algebraically closed fields over `R`.
* `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero`: over a test ring, the primes at which a
  class vanishes form an open set, and a class that vanishes at every prime is zero.
* `New.Variety.IsDetectedAtPoints`: the property of a coefficient F that classes over a test are
  detected at the residue fields of its primes (zero sets are open, and a class that vanishes at
  every prime is zero), and that extending a field test changes nothing; a structure with one field
  for each of these two properties.
* `New.Variety.IdealFamily.isDetectedAtPoints_of_proper`: for X proper over ℤ and I a family of
  ideals on X × Spec A, a coefficient that is ℤ/ℓ on the locus I = 0, this locus being dense, has
  that property. Idea: the locus W = {I = 0} is proper over A, and over a test c the cohomology with
  coefficients F is that of W_c with coefficients ℤ/ℓ.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosedLocal`: A is an absolutely integrally closed local domain: a
  local domain in which every monic polynomial of positive degree has a root.
* `New.Variety.IsCohomEquiv`: α : N' → N induces bijections Extⁿ(N, F) → Extⁿ(N', F) for all n.
* `New.Variety.locConstCoeff` Λ: the coefficient on test rings given by the locally constant
  functions Spec B → Λ.
* `New.Variety.IsTestCohomEquiv` Λ u: the map u of functors on rings, restricted to test rings,
  induces such bijections for the coefficient `locConstCoeff Λ`.
* `New.Variety.reprBy`: the functor h_A = Hom(A, −) represented by A.
* `New.Variety.IsCohomDense`: U ⊆ Y is dense for F if for every point h_A → Y the inclusion of the
  preimage of U in h_A is such an equivalence.
* `New.Variety.IdealFamily`: For a functor ι from C to commutative rings, ideals I_c of ι(c) such
  that I_b is generated by the image of I_a for every morphism a → b.
* `New.Variety.zeroPoints`: For s: X → h_R and a subset I of R, the subfunctor of points x ∈ X(B)
  whose structure map R → B sends I to 0; `New.Variety.unitPoints`: those whose structure map sends
  every element of I to a unit.

## Relation to the literature

Known result: Proper base change and invariance under extension of algebraically closed fields. Here
the coefficients are constant F_ℓ, the base is an absolutely integrally closed valuation ring, and
properness of a functor (`New.Variety.IsProperOver`) means a closed diagonal and a valuative
criterion. The proof reduces to spaces of places of a field and then uses Zorn's lemma on subrings
with a Mayer–Vietoris splitting, together with Kummer theory. Source: Artin, SGA 4 Exp. XII 5.1,
5.4, 5.5 (1973); Stacks Project Tag 095S; reduction to spaces of places as in Scholze, Étale
cohomology of diamonds (2017), Thm 19.2 and Lemma 19.4, after Huber, Math. Ann. 295 (1993).
-/

noncomputable section

/-!
## Proper base change over absolutely integrally closed valuation rings

Proper base change for ℤ/ℓ-cohomology on test rings. The proof works on spaces of places:
* `ResiduePlace.ValuativeLift s ξ`: for a point `ξ ∈ Y(P)`, with `P` absolutely flat with
  algebraically closed residue fields, a lift of `ξ` to the product of the valuation rings of all
  places of `P`.
* `ResiduePlace.placeSpace z`, `ResiduePlace.placeSpaceMap z`: its space of places, mapping to `Y`;
  `placeGraph x` is the ring of pairs `(t, c)` such that the place `x` gives `t ∈ P` the value `c`.
* `ResiduePlace.killingPlaces z q`: the places that give every element of the ideal `q` the value
  `0`; for `q` maximal, `ResiduePlace.placesFiniteOn z J B` are those among them that are finite
  on the subring `B` of the residue field at `q` and whose structure map kills the ideal `J`.
* `IsAcyclicOver σ Λ`: for `σ : T → h_B` on test rings, the locally constant functions on the
  spectrum of `B` give `H⁰(T, Λ)`, and `Hⁿ(T, Λ) = 0` for `n > 0`.
-/

section ProperBaseChange2

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.IsLocalRing _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Variety _root_.GRHReadable.New.Variety.ResiduePlace _root_.GRHReadable.New.Variety.absIntegrallyClosedSubrings _root_.Filter _root_.GRHReadable.New.Variety.Comparison _root_.ULift _root_.CategoryTheory.ULift _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.Subring _root_.Subring _root_.RingHom

section ValueMap

variable {Y : PointFunctor} {D P : CommRingCat} {s : Y ⟶ reprBy D} {ξ : Y.obj P}
  {z : ValuativeLift s ξ} {q : Ideal P} [q.IsMaximal] {J : Ideal D}

/-- For a place `y` with values in `C` that vanishes on the maximal ideal `q` of `P`, the ring map
from `finiteValueSubring z y` to `C` that sends the residue of `t` to the value of `y` at `t`. It
is well defined: a pair `(t, c)` of the graph `placeGraph y` with `t ∈ q` has `c = 0`. -/
def New.Variety.ResiduePlace.residueValue {C : CommRingCat} (y : killingPlaces z q C) :
    finiteValueSubring z y →+* C :=
  .liftOfSurjective _ (rangeRestrict_surjective _)
    ⟨(snd P C).domRestrict (placeGraph y.val), fun w hw ↦
      placeGraph_unique w.prop
        (y.prop w.val.1 ((ker_algebraMap_residueField q).le
          (congrArg Subtype.val (RingHom.mem_ker.mp hw))))⟩

/-- `residueValue y` sends the residue of `t` to `c` when `(t, c)` lies in the graph of `y`. -/
lemma New.Variety.ResiduePlace.residueValue_apply {C : CommRingCat}
    {y : killingPlaces z q C} {t : P} {c : C} (h_graph : (t, c) ∈ placeGraph y.val) :
    residueValue y ⟨_, ⟨(t, c), h_graph⟩, rfl⟩ = c :=
  liftOfSurjective_comp_apply ..

end ValueMap

end ProperBaseChange2

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.compactMean_eq_self _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral matrices over subrings: Smith normal form, Gelfand's condition and lattices

This file studies matrices over a commutative ring `A` that are integral with respect to a subring
`R`. The model is the ring of integral adeles inside the finite adeles. `New.IsIntMatrix R M` says
that all entries of `M` lie in `R`. The property `New.IsValuationPair R` says that of two elements
of `A` one divides the other over `R`, piece by piece along an idempotent of `R`. The file also
defines column lattices and indices of lattices, and studies principal congruence subgroups of
unitary groups.

## Main definitions and results

* `New.IsValuationPair.smith_normal_form`: a square matrix over `A` is diagonalized by row and
  column operations over a subring `R` that satisfies `New.IsValuationPair`.
* `New.exists_invTransposeGL_inv_eq`: for such a subring `O` of `R`, `gᵀ` lies in the double coset
  `GL n O * g * GL n O`.
* `New.IsHeckeFunction.heckeFun_adjoint`, `New.IsHeckeFunction.heckeFun_comm`: adjoints and
  commutativity of Hecke operators for `K = GL n O`, with `O` a valuation subring of a field.
* `New.submoduleIndex`, `New.denomIndex`: the relative index of two `R`-modules, and the index of
  the denominator of `a`. An infinite index is read as `0`.
* `New.colLattice`, `New.preimageLattice`: the span of the columns of `M`, and the vectors `M` makes
  integral.
* `New.unitaryLevel`: the principal congruence subgroup of the unitary group `New.U J`.

Notions from other files:
* `New.intGL n O`: for a subring `O` of `R`, the subgroup of `GL n R` of matrices that have,
  together with their inverse, all entries in `O`.
* `New.U J`: the unitary group of `J`, the `g` in `GL n R` with `gᴴ * J * g = J`.
* `New.heckeFun π K f`: the operator `∑ f g • π g`, summed over chosen representatives `g` of
  `G ⧸ K` (zero if infinitely many terms are nonzero).
* `New.IsHeckeFunction K f`: `f` is left and right `K`-invariant and supported on finitely many
  cosets `g K`.
* `New.levelSpace π K`: the vectors of the representation `π` that are fixed by `K`.

## Relation to the literature

Known result: Commutativity of the spherical Hecke algebra of GL_n. This file proves the case that
is used, by Gelfand's trick: over a valuation subring of a field the Hecke operators commute on
fixed vectors of a representation. Source: J. Tits, Reductive groups over local fields, Corvallis
1979, 3.3.3; T. Tamagawa, On the zeta functions of a division algebra, Ann. Math. 77 (1963).

Part of a known result: the valuation pairs and integral matrices of this file are groundwork for
Witt's extension theorem for unimodular hermitian lattices and for the Iwasawa decomposition (see
`Lib.Adelic.Witt.IwasawaDecomposition`).
-/

noncomputable section

/-!
## Generalised inverses and matrix factorisations over a field

* `New.exists_mul_add_mul_eq_one`: if the kernel of `x` lies in the column space of `y`, then
  `y * e + b * x = 1` for some matrices `e` and `b`.

`x.mulVecLin.range` is the column space of `x`.
-/

/-!
## Valuation pairs and cutting along idempotents

Cutting along an idempotent `e` of `A` replaces a matrix `g` by `e g + (1 - e)`.
-/

/-! ## Smith normal form over valuation pairs -/

/-!
## The inverse transpose and Gelfand's condition for GL_n at a place

The automorphism `g ↦ (gᵀ)⁻¹` of `GL n R`, written `transposeGL g⁻¹` (here `transposeGL g` is the
transpose `gᵀ` as an element of `GL n R`), preserves `GL n O`. When `O` satisfies
`New.IsValuationPair`, it sends `g⁻¹` into the double coset `GL n O * g * GL n O`. This is Gelfand's
condition for `K = GL n O`, where `O` is a valuation subring of a field.
-/

namespace New

open _root_.QuotientGroup _root_.GRHReadable.Matrix _root_.Matrix _root_.Units

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {O : Subring R}

variable {A W W' F : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] [Field F]
  {O : ValuationSubring F} {π : Representation A (GL n F) W} {π' : Representation A (GL n F) W'}
  {f f' : GL n F → A} {v : W}

/-! ### Gelfand's trick -/

/-- Let `O` be a valuation subring of a field `F`. A function `f` on `GL n F` that is left and right
invariant under `K = GL n O` and supported on finitely many cosets `g K` takes the same value at `g`
and at its transpose `invTransposeGL g⁻¹`. -/
lemma IsHeckeFunction.apply_invTransposeGL_inv (hf : IsHeckeFunction (intGL n O.toSubring) f)
    (g : GL n F) : f (invTransposeGL g⁻¹) = f g := by
  obtain ⟨k, hk, hg⟩ := exists_invTransposeGL_inv_eq (isValuationPair_valuationSubring O) g
  obtain ⟨-, hf_inv⟩ := hf
  simp [hg, hf_inv, hk, -map_inv]

/-- Gelfand's trick. Let `O` be a valuation subring of a field `F`, `K = GL n O` in `GL n F`, and
`π` a representation of `GL n F` over a commutative semiring `A` on `W`. For `f : GL n F → A`,
`heckeFun π K f` is the operator `∑ f g • π g` over representatives `g` of the cosets `g K`. If `f`
and `f'` are left and right `K`-invariant and each is supported on finitely many cosets `g K`, then
their operators commute on every vector `v` fixed by `K`.

This is the commutativity of the spherical Hecke algebra (Gelfand, Satake) for `GL n` and
`K = GL n O`, stated for its action on `K`-fixed vectors. -/
lemma IsHeckeFunction.heckeFun_comm (hf : IsHeckeFunction (intGL n O.toSubring) f)
    (hf' : IsHeckeFunction (intGL n O.toSubring) f')
    (hv : v ∈ levelSpace (A := A) π (intGL n O.toSubring)) :
    letI T : (GL n F → A) → Module.End A W := heckeFun π (intGL n O.toSubring)
    T f (T f' v) = T f' (T f v) := by
  set K : Subgroup (GL n F) := intGL n O.toSubring
  -- Both composites are operators of convolutions; compare these at each `x`.
  rw [hf'.heckeFun_heckeFun_eq_finsum hf hv, hf.heckeFun_heckeFun_eq_finsum hf' hv]
  congr with x
  obtain ⟨b, hb_mem, hb_eq⟩ : ∃ b ∈ K, invTransposeGL x⁻¹ = invTransposeGL b * x * b :=
    exists_invTransposeGL_inv_eq (isValuationPair_valuationSubring O) x
  have hb_mem' : invTransposeGL b ∈ K := (invTransposeGL_mem_intGL b).2 hb_mem
  -- The bijection `e : q ↦ x * b * invTransposeGL q` of the coset space exchanges the two
  -- convolutions term by term.
  let e : GL n F ⧸ K ≃ GL n F ⧸ K :=
    Quotient.congr (invTransposeGL.toEquiv.trans (.mulLeft (x * b))) fun g g' ↦ by
      simp [leftRel_apply, K, ← invTransposeGL_mem_intGL (g⁻¹ * g'), mul_assoc]
  have e_mk (g : GL n F) : e ↑g = ↑(x * b * invTransposeGL g) := rfl
  refine .trans (finsum_congr fun q ↦ ?_) (finsum_comp_equiv e)
  obtain ⟨k, hk⟩ : ∃ k : K, (e q).out = x * b * invTransposeGL q.out * k := by
    simpa [← e_mk] using mk_out_eq_mul K (x * b * invTransposeGL q.out)
  -- By invariance under the transpose the right sides are
  -- `f' (invTransposeGL x⁻¹ * invTransposeGL q.out)` and `f (invTransposeGL q.out)⁻¹`.
  have hf'_eq : f' (x * b * invTransposeGL q.out * k) = f' (q.out⁻¹ * x) := by
    rw [← hf'.apply_invTransposeGL_inv (q.out⁻¹ * x), _root_.mul_inv_rev, map_mul, hb_eq]
    simp [hf'.right, mul_assoc (invTransposeGL b), hb_mem']
  have hf_eq : f ((x * b * invTransposeGL q.out * k)⁻¹ * x) = f q.out := by
    rw [← hf.apply_invTransposeGL_inv q.out]
    simp [mul_assoc, hf.right, hb_mem]
  rw [hk, hf'_eq, hf_eq, mul_comm]

end New

/-!
## Lattices over adelic pairs: indices, column lattices, unitary levels

* `New.IsAdelic`: the properties of `Ô ⊂ 𝔸f` that are used, as a class on `R ⊂ A`.
-/

/-!
## A duality step for common vectors of two flags

`New.exists_mulVec_eq_of_annihilator`: a duality statement. If every linear form that kills certain
columns of two matrices `P`, `P'` takes the same value on `P X` and `P' Y`, then `X` and `Y` can be
changed in the coordinates of those columns so that the two vectors become equal. It is used to pass
from a vector common to two flags at one level to a common vector one level higher.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.ParahoricStructure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Parahoric and pro-p Iwahori subgroups of GL_n over a local field and U_t operators

This file develops the structure theory of `GL_n(F)` that is needed to describe representations by
their vectors of Iwahori level. Here `F` is a field with a discrete valuation and compact ring of
integers. The valuation `v` is multiplicative with values in `ℤᵐ⁰`, and `v x ≤ 1` means that `x` is
integral. The file defines the parahoric and pro-`p` Iwahori subgroups. For a complex representation
`ρ` of a group `G`, it also constructs the subrepresentation generated by a vector and the
subrepresentation of smooth vectors.

## Main definitions and results

* `New.blockParahoric`, `New.proIwahori`: parahoric subgroups and the pro-`p` Iwahori subgroup I₁.
  They are compact and open.
* `New.exists_iwasawa_bruhat`: the Iwasawa–Bruhat decomposition and the Iwahori factorisation.
* `New.iwahoriHeckeHom`: the operators `U_t` = (mean over I₁) ∘ `ρ(t)` on the I₁-fixed vectors are
  multiplicative in the dominant diagonal `t` (`New.dominantTorus`).
* `New.IsIwahoriEigen`, `New.IsExponent`: eigenvectors and eigenforms of the `U_t`. `New.torusChar`
  builds characters of the torus from characters of `Fˣ`.

Notions from other files:
* `New.IsSmoothRep`: The representation ρ is smooth: every vector is fixed by all g in some
  neighbourhood of 1.
* `New.intGL`: For a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.
* `New.parabolic`: The subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.diagGL`: The homomorphism sending a family of units of R to the diagonal matrix in GL_n(R)
  with these entries.
* `New.unitriangular lev R`: the matrices in GL_n(R) that agree with the identity matrix at every
  entry `(i, j)` with `lev j ≤ lev i`; for `lev = id` these are the upper unitriangular matrices.

## Relation to the literature

Known result: Iwasawa–Bruhat decomposition of GL_n over a local field, and the Iwahori
factorisation. Only existence is proved here. By row operations, every element is a unitriangular
matrix times a monomial matrix times an element of the pro-p Iwahori group, and that group factors
into upper and lower parts. The statement does not use double cosets, and uniqueness is not proved.
Source: Iwahori–Matsumoto, Publ. IHES 25 (1965); Casselman, Introduction to admissible
representations of p-adic groups: GL_n (notes), §13.

The last section proves conjugacy in I₁ t I₁, twisted by an isometric automorphism of the field
(`New.exists_inv_mul_mul_map_eq_diagGL_mul`). Source: Görtz–Haines–Kottwitz–Reuman, Compositio 146
(2010), Thm 1.1.5 (conjugacy in I t I).

See also `Lib.LocalGL.Iwahori.HeckeDegrees`.
-/

noncomputable section

/-!
## Iwahori level structure of GL_n and the operators U_t

`New.compactMean` is the mean over a compact subgroup, and `New.levelSpace ρ K` is the space of
vectors fixed by `K`.
-/

section IwahoriDefs

open _root_.GRHReadable.Finset _root_.Finset _root_.Units _root_.Equiv _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.IsLocalRing _root_.PEquiv

namespace New

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (σ : Perm n) {O : Subring R}

/-! ### Permutation matrices and residues -/

variable {i j : n} (hij : i ≠ j) {F : Type*} [Field F] [Valued F ℤᵐ⁰]

lemma permGL_mul_transvectionGL (hij : i ≠ j) (a : R) :
    permGL σ * transvectionGL hij a = transvectionGL (σ.injective.ne hij) a * permGL σ := by
  aesop (add simp [Perm.inv_def, transvection, Matrix.single, toMatrix_mul_apply, Matrix.one_apply,
    mul_toMatrix_toPEquiv])

/-! ### Parahoric and pro-`p` Iwahori subgroups -/

/-! ### Eigenforms, eigenvectors and characters of the torus -/

/-! ### Membership in the pro-`p` Iwahori subgroup -/

end New

end IwahoriDefs

/-! ## Cyclic subrepresentations and smooth vectors -/

/-!
## Twisted conjugacy in the double cosets of the pro-p Iwahori subgroup

Twisted conjugacy in the double coset `K t K` (`New.iwahoriDoubleCoset`) of the pro-`p` Iwahori
subgroup `K = New.proIwahori` of `GL_N(F)`. Here `t` is diagonal and the valuations `v` of its
entries increase strictly.

* `New.exists_inv_mul_mul_map_eq_diagGL_mul`: every `g ∈ K t K` can be moved by `g ↦ k⁻¹ g σ(k)`,
  `k ∈ K`, to `t d` with `d` diagonal in `K`. Here `σ` is a continuous endomorphism of `F` that
  keeps `v` and is surjective on `GL_N(F)`; it may be the identity.
* `New.eventually_pow_mul_mem_dominantTorus`: for all large `k`, `t ^ k * s` is dominant
  (`New.dominantTorus`).
* `New.diagGL_mem_proIwahori`: a diagonal matrix lies in `K` if and only if each entry is congruent
  to `1` modulo the maximal ideal.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic tests: tilts, Fontaine's map, covers by tests and flat base change

A cell is a p-complete, absolutely integrally closed valuation ring in which p is neither zero nor a
unit. A p-adic test c is a non-empty product S = `c.ProdRing` of cells over O_C. Its tilt is
S♭ = `c.TiltRing`. ξ generates the kernel of Fontaine's map θ : W(S♭) → S, and
π = `New.Variety.pFlat` is ξ mod p. The file computes the tilt and the kernel of θ for tests. For
perfect b, it identifies algebra maps b → S♭ with algebra maps O_C ⊗ W(b) → S (`wittFunctor` sends b
to W(b) over A_inf, and `algBaseChange OC` is O_C ⊗_{A_inf} –), so tilting is fully faithful on
tests. It also produces cells over primes and covers by tests, and proves flat base change for
ℤ[Y∘ι], for ι full, faithful and with covering points, when Y is affinely covered.

## Main definitions and results

* `New.Variety.PadicTest.tiltPiEquiv`, `New.Variety.PadicTest.isPerfectTorsionFree_tilt`: S♭ is the
  product of the tilts of the cells; it is perfect and has no π-torsion.
* `New.Variety.PadicTest.ker_theta`: the kernel of Fontaine's θ : W(S♭) → S is generated by ξ.
* `New.Variety.PadicTest.thetaIso`: O_C ⊗_{A_inf} W(S♭) ≅ S, naturally in the test.
* `New.Variety.homTiltIso`: for perfect `b`, algebra maps `b → c.TiltRing` correspond to algebra
  maps `O_C ⊗ W(b) → c.ProdRing` by `f ↦ θ ∘ W(f)`, naturally in the test `c`.
* `New.Variety.hasCoveringPoints_padic`: if an algebra has a point in some test, then all its points
  in tests factor through a single point.
* `New.Variety.IsAffinelyCovered.hasFlatBaseChange`, `New.Variety.hasFlatBaseChange_of_iso_reprBy`:
  ℤ[Y∘ι] has flat base change (`New.Variety.HasFlatBaseChange`: its base change maps are bijective
  in all degrees) for affinely covered Y, when ι is full, faithful and has covering points. ℤ[Y] has
  flat base change for Y isomorphic to the points of an O_C-algebra.

Notions from other files:
* `New.OC`: The ring of integers O_C of the field C_p of p-adic complex numbers.
* `New.Variety.PadicTest.algFunctor`: The functor from p-adic tests to commutative O_C-algebras
  sending a test to its product ring S with its structure map; `reprBy B` is the functor of points
  R ↦ (algebra maps B → R), and `Sigma F` is the type of pairs (c, point of `F c`).
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.IsAffinelyCovered`: `X` is separated and, after restriction along `ι`, covered by one
  affine: there are a `k`-algebra `B` and a point `y` of `X(B)` such that, for every object `c`,
  each point of `X(ι c)` is the image of `y` under some map `B → ι c`.

## Relation to the literature

Known result: Tilting and untilting for products of perfectoid valuation rings over O_C. Only
products of p-complete absolutely integrally closed valuation rings over O_C are treated, and such a
ring is recovered from the Witt vectors of its tilt. Tilting is fully faithful, and maps from a
perfect algebra to the tilt are maps from its untilt. Source: B. Bhatt, M. Morrow, P. Scholze,
Integral p-adic Hodge theory, Publ. Math. IHES 128 (2018), Lemma 3.10; P. Scholze, Perfectoid
spaces, Publ. Math. IHES 116 (2012), Theorem 5.2.

See also `Lib.PadicComparison.Descent.AlmostDescent` and `Lib.Cohomology.Etale.FilteredLimits`.
-/

noncomputable section

namespace New.Variety

/-!
## Tilts of tests and the kernel of Fontaine's map

* `New.Variety.PadicTest.exists_isQuotientByElem`: the quotient of S by an idempotent e ≠ 1 is again
  a test.
-/

/-! ## Maps into the tilt and full faithfulness of tilting -/

section TiltAdjunction

open _root_.NeZero _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.Function _root_.CategoryTheory.ConcreteCategory _root_.WittVector _root_.Perfection _root_.GRHReadable.New.Variety.PadicTest _root_.GRHReadable.New.Period _root_.CharP

variable {p : ℕ} [ThePrime p]

instance instFaithfulPadicTestCommAlgOCAlgFunctor : algFunctor.Faithful := ⟨congrArg hom⟩

end TiltAdjunction

/-!
## Cells over primes, covers by tests and flat base change

* `New.Variety.IsAffinelyCovered.devissage_bijective`: dévissage from representable to affinely
  covered functors.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Charts
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isLocalGalois_padic _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.OC end GRHReadable.New.OC
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.OC end GRHReadable.New.Period.OC
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Power series charts Λ⟦z⟧ in A_inf: Weierstrass division and fixed elements

A chart `c` presents a power series ring `S = Λ⟦z⟧` inside `New.Period.Ainf` (A_inf), the Witt
vectors of the tilt `New.Period.OFlat` of the integers of `ℂ_p`. Here `Λ` is the ring of Witt
vectors of the field with `p ^ f` elements, and `z = [ϖ^♭]` is the Teichmüller lift of the chart's
element `ϖ^♭ = c.varpiFlat` of the tilt (`c.seriesMap_X`). The chart sends `X ^ e * A + p`, where
`A` is the unit series `c.unitSeries`, to a generator `E` of the kernel of Fontaine's map `θ`
(`New.Period.theta`). ξ = `New.Period.xi` also generates the kernel of `θ`. `New.Gp p` = G_p, the
absolute Galois group of `ℚ_p`, acts on A_inf; the class `ThePrime p` fixes the prime `p`
throughout. The maps `θ ∘ φ^{-n}` show that elements of the tilt fixed by the Galois elements fixing
`S` are approximated from `S`. `S`-linear maps of A_inf extend to B^+ = `BPlus` = A_max[1/p], where
A_max = `Amax` has image `amaxImage` in B^+.

This file constructs charts and their ring `S`, and gives A_inf a topological basis over `S`. It
proves that Frobenius preserves `S` and proves Weierstrass division by `φ^n E`. It studies the maps
`θ ∘ φ^{-n}` and proves the approximation theorem for fixed elements of the tilt. The extension of
`S`-linear maps to B^+ is treated in `Lib.PadicHodge.Kisin.Bicommutant`.

## Main definitions and results

* `New.Lift.Chart.φ`: Frobenius preserves `S`. `New.Lift.Chart.weierstrass_division`: division by
  `φ^n E`.
* `New.Lift.thetaPhiInv`: the map `θ ∘ φ^{-n}` to the integers of `ℂ_p`. Modulo `p` it is the `n`-th
  component of the reduction modulo `p` (`New.Lift.mk_thetaPhiInv_eq_coeff`), and its kernel is
  generated by `φ^n E` (`New.Lift.frobE_dvd_iff`).
* `New.Lift.Chart.eventually_exists_coeff_eq_of_fixed`: the approximation theorem, from Ax's theorem
  (`New.Period.ax_mem_closure_fixedField`) and `New.Lift.Chart.mem_of_fixed_thetaPhiInvS`.

Notions from other files:
* `New.Lift.AdicBasis`: A topological basis of `M` over `S` for the `I`-adic topology: vectors `b i`
  whose finite combinations are dense, with linear forms `coord i` on `M` that read off the
  coefficients of a finite combination.
* `New.Period.FrobGal`: The monoid ℕ × G_p; the pair (n, g) acts on A_inf as φ^n g.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift

/-!
## Charts, Frobenius and Weierstrass division

* `New.Lift.Chart.dvd_smul_sub_of_fixesLambda`, `New.Lift.Chart.smul_theta_of_fixesThetaZ`: the
  Galois action on `S` is controlled by the action on `Λ` and on `z`.
-/

/-!
## The maps θφ^{-n} and approximation of fixed elements

An element of the tilt is a sequence of components `PreTilt.coeff n` in the integers of `ℂ_p` modulo
`p`, each the `p`-th power of the next; `constantCoeff` is reduction of Witt vectors modulo `p`.

* `New.Lift.thetaPhiInv`: the map θ ∘ φ^{-n}; modulo `p` it reads off the `n`-th component
  (`New.Lift.mk_thetaPhiInv_eq_coeff`), and its kernel is generated by φ^n E
  (`New.Lift.frobE_dvd_iff`).
* `New.Lift.Chart.mem_of_fixed_thetaPhiInvS`: Galois theory for the values of these maps on `S`,
  which are algebraic over `ℚ_p`.
* `New.Lift.Chart.eventually_exists_coeff_eq_of_fixed`: an element of the tilt fixed by the
  Galois elements that fix `S` has each component approximated by values on `S`.
-/

section ChartFixedPoints

open _root_.GRHReadable.New.Period _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.RingEquiv _root_.PreTilt _root_.GRHReadable.Set _root_.Set _root_.NeZero _root_.GRHReadable.New.OC _root_.GRHReadable.New.Period.OC _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.Algebra _root_.Ideal.Algebra _root_.RingHom _root_.Algebra.RingHom _root_.nonZeroDivisors

variable {p : ℕ} [ThePrime p] (c : Chart) (n : ℕ)

namespace Chart

/-- Let `c.S` be the image in A_inf of the chart's map Λ⟦X⟧ → A_inf, and let y ∈ O^♭ be fixed by
every g ∈ G_p that fixes S pointwise. Then for every N and all large n, the N-th component of y in
O_C/p equals the n-th component of the 0-th Witt component (an element of O^♭) of some s ∈ S. -/
lemma eventually_exists_coeff_eq_of_fixed {y : OFlat}
    (h : ∀ g : Gp p, (∀ s : c.S, g • s.val = s) → g • y = y) (N : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ s : c.S, y.coeff N = PreTilt.coeff n s.val.constantCoeff := by
  -- By Ax's theorem `t = θ φ^{-N} [y]` is congruent modulo `p` to an algebraic `x` with the same
  -- invariance. Galois theory puts `x` in the `ℚ_[p]`-algebra generated by the `thetaPhiInvS n s`,
  -- so `a • x` is a value `thetaPhiInvS n s` for some `a ≠ 0` in `ℤ_[p]`. An `S`-linear retraction
  -- of `Ainf` onto `S` lets us divide by `a` inside `S`.
  let t : OC := thetaPhiInv N (teichmuller p y)
  have t_fixed (g : Gp p) (hg : g ∈ fixingSubgroup (Gp p) c.S.carrier) : g • (t : ℂ_[p]) = t := by
    -- `g` acts on `Ainf` through the monoid `FrobGal`, and commutes with Teichmüller lifts.
    have h_teich : g • teichmuller p y = teichmuller p (g • y) := smul_teichmuller _ _
    simp only [t, ← coe_smul, ← thetaPhiInv_smul, h_teich, h g hg]
  obtain ⟨_, ⟨x, x_fixed, rfl⟩, x_near : ‖(t : ℂ_[p]) - x‖ < ‖(p : ℂ_[p])‖⟩ :=
    SeminormedAddCommGroup.mem_closure_iff.mp (ax_mem_closure_fixedField _ t_fixed) ‖(p : ℂ_[p])‖
      (by simp [NeZero.ne])
  -- The ranges increase, because `thetaPhiInvS (n + 1) (φ s) = thetaPhiInvS n s`.
  have h_succ (n : ℕ) (s : c.S) : c.thetaPhiInvS (n + 1) (c.φ s) = c.thetaPhiInvS n s := by
    simp [φ]
  have mono : Monotone fun n ↦ (c.thetaPhiInvS n).range :=
    monotone_nat_of_le_succ fun n x ⟨s, hs⟩ ↦ ⟨c.φ s, (h_succ n s).trans hs⟩
  -- An element `g` that fixes all values `thetaPhiInvS n s` fixes `S`, since `g • s - s` is
  -- killed by every `thetaPhiInv n`; hence `g` fixes `x`.
  have x_mem : ↑x ∈ adjoin ℚ_[p] (SetLike.coe (⨆ n, (c.thetaPhiInvS n).range)) := by
    refine c.mem_of_fixed_thetaPhiInvS fun g hg ↦
      x_fixed ⟨g, fun s ↦ eq_of_sub_eq_zero (eq_zero_of_forall_thetaPhiInv_eq_zero fun n ↦ ?_)⟩
    -- `g` fixes the value of `s` under `thetaPhiInvS n`, which lies in the adjoined algebra.
    let s_S : c.S := ⟨s, s.property⟩
    have h_fix_val : g • c.thetaPhiInvS n s_S = c.thetaPhiInvS n s_S :=
      hg n _ ⟨s_S, rfl⟩ (subset_adjoin (mem_iSup_of_mem n ⟨s_S, rfl⟩))
    simpa [s_S, Subtype.ext_iff, sub_eq_zero] using h_fix_val
  -- Clear denominators: `a • x` lies in the `ℤ_[p]`-algebra, the increasing union of the ranges.
  obtain ⟨⟨a, ha⟩, ax_mem⟩ : ∃ a : ℤ_[p]⁰,
      a • (x : ℂ_[p]) ∈ adjoin ℤ_[p] (SetLike.coe (⨆ n, (c.thetaPhiInvS n).range)) :=
    multiple_mem_adjoin_of_mem_localization_adjoin ℤ_[p]⁰ (hx := x_mem)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, a • (x : ℂ_[p]) ∈ ((c.thetaPhiInvS n₀).range : Set ℂ_[p]) :=
    mem_iUnion.mp ((Subalgebra.coe_iSup_of_directed mono.directed_le).le (adjoin_le le_rfl ax_mem))
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
  obtain ⟨s, hs⟩ : ∃ s : c.S, (thetaPhiInv n s.val : ℂ_[p]) = a • (x : ℂ_[p]) := mono hn hn₀
  obtain ⟨α, hα⟩ : ∃ α : c.S, (thetaPhiInv n α.val : ℂ_[p]) = a • (1 : ℂ_[p]) :=
    (c.thetaPhiInvS n).range.smul_mem (one_mem _) a
  -- `x = t - (t - x)` is integral, so the value `a` of `α` divides the value `a • x` of `s`.
  let x_int : OC := t - ⟨(t : ℂ_[p]) - x, mem_valRingCp.mpr (x_near.trans norm_p_lt_one).le⟩
  have hx_int : (x_int : ℂ_[p]) = x := by simp [x_int]
  have dvd : thetaPhiInv n α.val ∣ thetaPhiInv n s.val := by
    refine ⟨x_int, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, hs, hα, hx_int, smul_one_mul]
  -- The coordinate `c.coord₀` is the retraction (`coord₀_coe`).
  obtain ⟨s', hs'⟩ : ∃ s' : c.S, thetaPhiInv n (s - α * s').val = 0 := by
    simpa only [coord₀_coe, dvd_iff_coe_dvd, frobE_dvd_iff] using
      c.exists_frobE_dvd_sub_of_dvd n c.coord₀ α s dvd
  -- Cancelling `a`, the value of `s'` is `x`, which is congruent to `t` modulo `p`.
  have h_mul : thetaPhiInv n s.val = thetaPhiInv n α.val * thetaPhiInv n s'.val := by
    rw [← sub_eq_zero, ← map_mul, ← map_sub]
    exact hs'
  have h_smul : a • (x : ℂ_[p]) = a • (thetaPhiInv n s'.val : ℂ_[p]) := by
    rw [← hs, h_mul, MulMemClass.coe_mul, hα, smul_one_mul]
  have h_x_eq : (x : ℂ_[p]) = thetaPhiInv n s'.val := by
    rw [← algebraMap_smul ℚ_[p] a, ← algebraMap_smul ℚ_[p] a] at h_smul
    exact smul_right_injective ℂ_[p] (by simpa using ne_zero ha) h_smul
  have congr_p : ↑p ∣ t - thetaPhiInv n s'.val := by
    rw [valRingCp.dvd_iff_norm_le, AddSubgroupClass.coe_sub, ← h_x_eq]
    exact x_near.le
  -- Modulo `p`, `thetaPhiInv N [y]` reads off `y.coeff N` (`mk_thetaPhiInv_eq_coeff`).
  exact ⟨s', by simpa [t, mk_thetaPhiInv_eq_coeff] using mk_span_eq_iff_dvd_sub.mpr congr_p⟩

end Chart

end ChartFixedPoints

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Bicommutant
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isLocalGalois_padic _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ring S_B of a chart and extension of S-linear maps of A_inf to B^+

This file works in B^+ = `BPlus` = A_max[1/p], where A_max = `Amax` has image `amaxImage` in B^+.
It defines the ring S_B of a chart, the elements of B^+ whose multiplication commutes with all
`S`-linear maps of B^+ that keep `amaxImage`. It shows that S_B is the closure of `S[E/p]` with `p`
inverted, and that every `S`-linear map of A_inf extends to an S_B-linear map of B^+ that keeps
`amaxImage`. Most identities for the extensions are checked on A_inf by a density principle: an
additive map of B^+ that keeps `amaxImage` and kills A_inf is zero
(`New.Lift.Chart.eq_zero_of_map_ainfToBPlus_eq_zero`). The file ends with results on divisibility
by `z` in B^+.

## Main definitions and results

* `New.Lift.Chart.bicommutant`: the ring S_B of the elements of B^+ whose multiplication commutes
  with all S-linear maps B^+ → B^+ that keep the image of A_max.
* `New.Lift.Chart.extendToBPlus`: an S-linear map of A_inf extends to an S_B-linear map of B^+
  keeping the image of A_max.

Notions from other files:
* `New.Period.Amax`: Colmez's period ring A_max, the p-adic completion of A_inf[X]/(pX − ξ).
* `New.Period.FrobGal`: The monoid ℕ × G_p; the pair (n, g) acts on A_inf as φ^n g.
* `New.Lift.Chart.S`: the ring `S`, the image in A_inf of the chart's map Λ[[X]] → A_inf.
* `New.Lift.Chart.E`: the image `E` in `S` of the series X^e A + p; it equals ξ times a unit.
* `New.Lift.Chart.adicBasis`: a chosen (p, z)-adic topological basis of A_inf over `S`, whose
  coordinate at `New.Lift.Chart.oneIndex` is the identity on `S`.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift

section ChartScalars

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.BPlus _root_.GRHReadable.New.Period.Amax _root_.GRHReadable.Ideal _root_.Ideal _root_.IsScalarTower _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.GRHReadable.New.Variety _root_.Filter _root_.NeZero

variable {p : ℕ} [ThePrime p] (c : Chart)

/-! ### Preliminaries on B^+ -/

namespace Chart

/-! ### The density principle and membership in S_B -/

/-- The inverse of `p` in B^+ lies in S_B = `c.bicommutant`. -/
lemma exists_bicommutant_mul_p_eq_one : ∃ u ∈ c.bicommutant, u * p = 1 := by
  -- `p` and the product `p * p⁻¹ = 1` lie in `c.bicommutant`.
  refine ⟨↑isUnit_p.unit⁻¹, c.mem_bicommutant_of_mul (natCast_mem c.bicommutant p)
    isUnit_p.ne_zero ?_, isUnit_p.val_inv_mul⟩
  simp [one_mem]

/-! ### Coordinates, Frobenius and decompositions on S_B -/

/-- The Frobenius of B^+ maps S_B = `c.bicommutant` into itself. -/
lemma frobEnd_mem_bicommutant {y : BPlus} (hy : y ∈ c.bicommutant) :
    frobEnd y ∈ c.bicommutant := by
  -- `y = extendedCoord oneIndex y`, and `φ` maps the values of the coordinate, which lie in `S`,
  -- into `S`.
  rw [← c.extendedCoord_oneIndex_eq_self hy]
  exact c.smul_extendToBPlus_mem_bicommutant fun a ↦
    (c.φ (c.adicBasis.coord c.oneIndex a)).property

/-- The image of `φ E` in B^+ has an inverse in S_B = `c.bicommutant`. -/
lemma exists_bicommutant_mul_phi_E_eq_one : ∃ u ∈ c.bicommutant, u * ainfToBPlus (c.φ c.E) = 1 := by
  -- `φ E` is associated to `φ ξ`, hence to `p` in `Amax`, and `p` is a unit of `BPlus`.
  have h_assoc : Associated (p : Amax) (algebraMap Ainf Amax (frobEnd c.E.val)) :=
    associated_p_frobEnd_xi.trans ((c.associated_E_xi.map frobEnd).map (algebraMap Ainf Amax)).symm
  have h_unit : IsUnit (ainfToBPlus (c.φ c.E)) := by
    -- `ainfToBPlus` is the composite of the maps `Ainf → Amax → BPlus`.
    show IsUnit (algebraMap Amax BPlus (algebraMap Ainf Amax (frobEnd c.E.val)))
    exact (h_assoc.map (algebraMap Amax BPlus)).isUnit (by rw [map_natCast]; exact isUnit_p)
  -- The inverse lies in `c.bicommutant`, as `φ E` and the product `1` do.
  refine ⟨↑h_unit.unit⁻¹, c.mem_bicommutant_of_mul (ainfToBPlus_mem_bicommutant (c.φ c.E))
    h_unit.ne_zero ?_, h_unit.val_inv_mul⟩
  simp [one_mem]

/-! ### Divisibility by z -/

/-- If `g` in G_p fixes the constants `WittFq c.f` pointwise and `y` is in S_B = `c.bicommutant`,
then `z` divides `g • y - y` in B^+. -/
lemma z_dvd_sub {y : BPlus} {g : Gp p} (hg : FixesLambda c.f g) (hy : y ∈ c.bicommutant) :
    ainfToBPlus c.z ∣ g • y - y := by
  -- In `p ^ k * y = w + z * x` the constant `w` is fixed by `g`, and `z` divides `g • z`;
  -- the unit `p ^ k` cancels.
  obtain ⟨k, w, x, -, hk⟩ : ∃ (k : ℕ) (w : WittFq c.f), ∃ x ∈ c.bicommutant,
      (p : BPlus) ^ k * y = ainfToBPlus (algebraMap (WittFq c.f) Ainf w) + ainfToBPlus c.z * x :=
    (c.eventually_exists_pow_mul_eq_add_z_mul hy).exists
  obtain ⟨u, hu⟩ : c.z.val ∣ g • c.z.val := by
    -- `erw`: `g` acts on `Ainf` as its image in `FrobGal`, the action of `smul_teichmuller`.
    erw [z_eq_teichmuller, smul_teichmuller]
    simp [map_dvd, untilt_dvd_iff.mp, valRingCp.dvd_iff_norm_le, untilt_frobGal_smul]
  have h_dvd : ainfToBPlus c.z ∣ g • ((p : BPlus) ^ k * y) - (p : BPlus) ^ k * y := by
    rw [hk]
    simp [hg, hu, mul_assoc, ← mul_sub, -isUnit_map_iff]
  simpa [← mul_sub, IsUnit.pow, -isUnit_map_iff] using h_dvd

end Chart

end ChartScalars

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.AdelicFrames
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic frames over a CM field, torsion classes, period lattices and period maps

This file develops the linear algebra over a CM field `E` used to count points. `New.CMBase E` fixes
a CM type `Φ` and a base infinite place `v₀`, where the signature condition is imposed.
`New.AdelicTorsion E n` is `(𝔸f E / Ô E)ⁿ`, an adelic model of `(E / 𝓞 E)ⁿ`. Here `𝔸f E` is the ring
of finite adeles and `Ô E` the ring of integral finite adeles. `New.Variety.torsionClass` is the
class map. Adelic frames give lattices of rational vectors in `(E ⊗ ℝ)ⁿ`, which are shown to be
discrete and full. A complex matrix gives a complex structure on this space.

## Main definitions and results

* `New.Variety.IsFrameFor β x`: `xᴴ β x` is a scalar matrix `ε • 1` with `ε` a unit of `Ẑ = Ô ℚ`.
* `New.Variety.IsSignedFrame x J`: `x` is a frame of some `β` that is positive definite at every
  infinite place other than `v₀`, with `β J` positive definite at `v₀`.
* `New.Variety.ModuliPoint`: points `(x, J, P)` at infinite level, with the action
  `New.Variety.ModuliPoint.act` and the isomorphisms `New.Variety.ModuliPoint.IsLevelIso` at a level
  `K`.
* `New.Variety.IsPeriodMap`: a map onto a complex vector space that carries the complex structure
  `i J` at `v₀` and `i` at the other infinite places to multiplication by `i`.
* `New.Variety.exists_matrix_torsionClass_eq`: an `𝓞 E`-linear map `Eⁿ → AdelicTorsion E n` is
  `y ↦ torsionClass (h y)` for an adelic matrix `h`, found by compactness of `Ô`.

Notions from other files:
* `𝔸f E`, `Ô E`: the finite adeles of `E` and the integral ones (the product of the completions of
  `𝓞 E`); `finAdeleIncl ℚ E` maps the finite adeles of `ℚ` into those of `E`.
* `New.CMType E`: a CM type, a complex embedding `Φ w` for every infinite place `w` of `E`;
  `FinComplexSpace V`: `V` is a finite-dimensional complex vector space with its topology.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.IntegralModel.TowerExistence`
for sources.
-/

noncomputable section

/-!
## Adelic frames, the similitude group and the signature condition

* `New.Variety.GU`, `New.Variety.GUPlus`: the finite adelic similitudes, and those whose inverse is
  integral.
* `New.Variety.IsSignedFrame.mul`: `New.Variety.IsSignedFrame x J` is kept by
  `(x, J) ↦ (z x g, z J z⁻¹)` for `z ∈ GL_n(E)` and a similitude `g`.
-/

section Frames

open _root_.NumberField _root_.ConjAct _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.ComplexOrder _root_.Pointwise

namespace New

export CMBase (v₀)

variable (E : Type) [Field E] [NumberField E] (n : Type) [Fintype n] [IsCMField E]

namespace Variety

variable {E n} [DecidableEq n] (β : Matrix n n E) (x : GL n (𝔸f E))

/-! ### Frames and similitudes -/

variable (E n)

/-- The monoid of similitudes `g` whose inverse has integral entries, that is, which enlarge the
standard lattice. It is the intersection of `GU` with the inverse of the monoid of integral
matrices, with the carrier written out. -/
def GUPlus : Submonoid (GL n (𝔸f E)) :=
  Submonoid.copy (M := GL n (𝔸f E))
    ((GU E n).toSubmonoid ⊓ ((Ô E).matrix.toSubmonoid.comap (Units.coeHom (Matrix n n (𝔸f E))))⁻¹)
    {g ∈ GU E n | ∀ i j : n, g⁻¹ i j ∈ Ô E} rfl

end Variety

end New

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n]
  {β : Matrix n n E} (x : GL n (𝔸f E)) (z : GL n E) (J : Matrix n n ℂ)

lemma mem_GUPlus_iff {g : GL n (𝔸f E)} :
    g ∈ GUPlus E n ↔ g ∈ GU E n ∧ ∀ i j : n, (g⁻¹ : GL n (𝔸f E)) i j ∈ Ô E :=
  Iff.rfl

/-! ### Reflections and the signature condition -/

/-- The signature condition is kept when `x` is multiplied by a rational matrix `z` on the left
and a similitude `g` on the right, and `J` is conjugated by `z` at the base place:
`ratConj z J = Φ v₀ (z) J Φ v₀ (z)⁻¹`, where `Φ w` is the complex embedding of `E` at the infinite
place `w` given by the CM type and `v₀` is the base place. -/
lemma IsSignedFrame.mul {x : GL n (𝔸f E)} {J : Matrix n n ℂ} (h : IsSignedFrame x J) (z : GL n E)
    {g : GL n (𝔸f E)} (hg_GU : g ∈ GU E n) :
    IsSignedFrame (toFinGL z * x * g) (ratConj z J) := by
  -- If `β` serves for `x` and `g` is a frame of the scalar form `c > 0`, then `c • z⁻¹ᴴ β z⁻¹`
  -- serves for `z x g`.
  obtain ⟨c, hc, hg⟩ := hg_GU
  obtain ⟨β, h_frame, h_pos⟩ := h
  have h_conj : IsFrameFor ((z⁻¹).valᴴ * β * (z⁻¹).val) (toFinGL z * x) :=
    (IsFrameFor.conj_iff (toFinGL z * x) z⁻¹).mpr (by simpa using h_frame)
  refine ⟨(c : E) • ((z⁻¹).valᴴ * β * (z⁻¹).val), h_conj.mul_iff.mpr hg, fun w ↦ ?_⟩
  -- At `w` the new matrix is the old positive definite one, scaled by `c` and transported by `z⁻¹`;
  -- at `v₀` the `z⁻¹` of the form cancels `z` in `z J z⁻¹`.
  have h_eq : ((c : E) • ((z⁻¹).valᴴ * β * (z⁻¹).val)).map (Φ w) * ite (w = v₀) (ratConj z J) 1 =
      star (z⁻¹.map (Φ w)).val * c • (β.map (Φ w) * ite (w = v₀) J 1) * (z⁻¹.map (Φ w)).val := by
    obtain rfl | hw := eq_or_ne w v₀ <;>
      simp [*, ratConj, units_smul_def, mul_assoc, ↓map_smul', ↓map_conjTranspose_mul_mul,
        ↓← val_map_apply, Rat.cast_smul_eq_qsmul, star_eq_conjTranspose]
  rw [h_eq]
  exact (z⁻¹.map (Φ w)).isUnit.posDef_star_left_conjugate_iff.mpr ((h_pos w).smul hc)

end New.Variety

end Frames

/-!
## Torsion classes of adelic vectors

* `New.torsionClass_eq_iff`: two vectors have the same class exactly when their difference is
  integral at every entry.
-/

/-!
## Points at infinite level, period lattices and period maps

The dictionary between adelic data and complex tori.
-/

section ModuliPoint

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix

namespace New.Variety

variable (E n : Type) [Field E] [CMBase E] [Fintype n] [DecidableEq n]

/-! ### The real space and points at infinite level -/

variable {E n} {V : Type} [FinComplexSpace.{0} V] (ℓ : Matrix n n ℂ)
  (Q : RealVectors E n ≃L[ℝ] V) {ν : ℕ} (K : Subgroup (GL n (𝔸f E))) (z : GL n E)
  (a b : ModuliPoint E n ν)

/-! ### Rational vectors, frames and lattices -/

/-! ### The action on points and isomorphisms at a level -/

/-- The action on a point `a = (x, J, P)` of an adelic similitude `g` and of integers `α i` of
`E`: the result is `(x g, J, α i • P i)`, where `α i` acts on `(E ⊗ ℝ)ⁿ` through the CM type. -/
def ModuliPoint.act (g : GUPlus E n) (α : Fin ν → 𝓞 E := 1) : ModuliPoint E n ν where
  frame := a.frame * g
  reflection := a.reflection
  markedPoint i := cmEmbedding (α i).val • a.markedPoint i
  isSignedFrame := by
    -- `g` is a similitude, and the rational matrix `1` leaves `x` and `J` unchanged
    obtain ⟨hg_GU, -⟩ := mem_GUPlus_iff.mp g.prop
    simpa [ratConj] using a.isSignedFrame.mul 1 hg_GU
  isReflection := a.isReflection

end New.Variety

end ModuliPoint

/-!
## Lattices of rational vectors with given torsion class

Rational vectors `y ∈ Eⁿ` have a torsion class `New.Variety.frameTorsionClass g y`, the class of
`g⁻¹ y` in `(𝔸_f / Ô)ⁿ`, and an image `New.Variety.toRealVectors y` in `(E ⊗ ℝ)ⁿ` by the CM type.
-/

/-!
## Period maps: dimension, conjugation and complex multiplication

Linear algebra of a period map `Q : (E ⊗ ℝ)ⁿ ≃ V`, a real isomorphism from
`New.Variety.RealVectors E n` onto a complex vector space.

* `New.Variety.IsPeriodMap.ratConj_eq`: a complex linear map induced by `z ∈ GL n E` conjugates the
  two complex structures.
-/

/-! ## Linear maps to the adelic torsion module -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.PELThetaTori
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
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

/-- The data `D` are good at the ideal `w` of `𝓞 E` when the following hold. Neither `r` nor the
order of `T` lies in `w`. There are a prime number `p` in `w` and an integer `b` congruent to `β`
modulo `w` such that `β - b` and `star β - b` are coprime. The ideal of `𝔑` and `w` times the ideal
of `p` and `star β - b` together generate the unit ideal. Some finite place `v ≠ w` contains both
`p` and `β - b`. -/
def IsGoodAt (w : Ideal (𝓞 E)) : Prop :=
  -- (a) `w` contains neither `r` nor the order of `T`
  (↑D.paddedNorm ∉ w ∧ ↑(Nat.card D.dualTorsion) ∉ w) ∧
  -- (b) `w` contains a prime number `p` and `β - b`, `b` an integer
  ∃ (p : ℕ) (b : ℤ),
    Nat.Prime p ∧ ↑p ∈ w ∧ D.β - (b : ℤ) ∈ w ∧
    -- (c) `β - b` is coprime to its conjugate
    IsCoprime (D.β - b) (star D.β - b) ∧
    -- (d) the level is coprime to the product of `w` and the ideal `(p, star β - b)`
    Ideal.span {D.level} ⊔ w * Ideal.span {↑p, star D.β - b} = ⊤ ∧
    -- (e) a nonzero prime other than `w` also contains `p` and `β - b`
    ∃ v : FinPlace E, v ≠ w ∧ ↑p ∈ v.asIdeal ∧ D.β - b ∈ v.asIdeal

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

open _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Submodule _root_.GRHReadable.New.Variety _root_.Complex _root_.Function _root_.NumberField _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.thetaSpace _root_.GRHReadable.New.IsAppellHumbert _root_.GRHReadable.New.PEL

/-! ### Lifts of torsion classes, the action of `𝓞 E` and theta tori -/

namespace ThetaTori

namespace PeriodMap

/-! ### Lattices over groups of torsion classes and their duals -/

/-! ### The bicharacter on `T` and the theta coordinates -/

end PeriodMap

end ThetaTori

end New

end
end GRHReadable
end


