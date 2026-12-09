-- Prove2me | solution 1 for GRHReadable.New.DiscreteModule.FiniteKilledFixedInj.isHigmanProjective_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-09T21:21:19.296276+00:00
-- url     : https://prove2.me/submissions/80138a2e-d62e-4001-9de4-8d96287471e5

import Mathlib
import Definitions.hex_45.hex_22.Def_GRHReadableT011

section
-- module Solutions.GRHReadable.Lib.General.Algebra.CartanMap
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Higman's criterion, dévissage and multiplicative functions on finite modules (Cartan map)

Tools that reduce a statement about finite `l`-power-torsion discrete `G`-modules to simple cases;
they serve the inequality of local duality (`Lib.ClassField.LocalDuality.DualityInequality`) and the
cocycle counts of `Lib.ClassField.GreenbergWiles.CocycleCounts`.

* `New.DiscreteModule.IsHigmanProjective`: Higman's criterion, some additive `τ` has `∑ g τ g⁻¹ = 1`
  over `G ⧸ Q`.
* `New.DiscreteModule.FiniteKilledFixedInj`: the module is finite, killed by `n` and fixed by `Q`,
  and `ρ z - m` is injective on it.
* `New.DiscreteModule.diagonalPermModule`: the functions `Y → A` with the diagonal action of `G`.
* `New.DiscreteModule.devissage_induction`: dévissage to modules killed by `l` and fixed by a normal
  subgroup `P`.
* `New.DiscreteModule.exists_open_sylow`: an open `P ≥ U` of index prime to `l` whose elements have
  an `l`-power power in `U`.
* `New.DiscreteModule.IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective`: on the finite
  modules killed by `l` and fixed by `U` with `ρ z - 1` injective, `z` central modulo `U`, a
  function with values in `ℚ≥0` that is multiplicative in short exact sequences is `1` as soon as it
  is `1` on the modules with Higman's property.

Notions from other files:
* `New.DiscreteModule R G`: an `R`-module with the discrete topology and a continuous `R`-linear
  action `ρ` of the topological group `G`.

## Relation to the literature

Known result: The Cartan map has finite cokernel. It is stated for multiplicative functions with
nonnegative rational values on finite modules killed by a prime on which one element, central modulo
the level, fixes no nonzero vector, with projectivity read as Higman's property. It is proved using
functions on two parallel affine hyperplanes instead of Brauer characters or Artin induction.
Source: J.-P. Serre, Linear Representations of Finite Groups (1977), Thm 35; for the route by
induction from cyclic subgroups in the local Euler characteristic formula, Milne, Arithmetic Duality
Theorems, I 2.10-2.12.
-/

namespace New.DiscreteModule

open _root_.MulAction _root_.Equiv _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Equiv.Finset _root_.GRHReadable.Finite _root_.Finite _root_.Submonoid _root_.Function _root_.commutatorElement _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Module.End _root_.Fintype

attribute [local instance low] Fintype.ofFinite

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]

/-! ### Finite modules, Higman's criterion and function modules -/

/-- Let `Q` have finite index in `G`. If `A` is killed by an integer `n` prime to the index of `Q`,
then `A` satisfies Higman's criterion relative to `Q`. -/
lemma isHigmanProjective_of_coprime_index {n : ℕ} {Q : Subgroup G} [Finite (G ⧸ Q)]
    {A : DiscreteModule R G} (h_killed : ∀ a : A, n • a = 0) (h_coprime : n.Coprime Q.index) :
    A.IsHigmanProjective Q := by
  -- with `a * n + b * [G : Q] = 1`, take `b` times the identity; `n` kills `A`
  obtain ⟨a, b, bezout⟩ : ∃ a b : ℤ, a * n + b * Q.index = 1 := h_coprime.isCoprime
  refine ⟨b • AddMonoidHom.id A, fun x ↦ ?_⟩
  have h_smul : (a * n + b * Q.index) • x = x := by rw [bezout, one_smul]
  simpa [add_smul, mul_smul, h_killed, mul_comm b, Subgroup.index] using h_smul

/-- Let `Q` have finite index in `G`, and let `A` be finite, killed by `n` and fixed by `Q`, with
`ρ z - m` injective. If `n` is prime to the index of `Q`, then `A` satisfies Higman's criterion
relative to `Q`. -/
lemma FiniteKilledFixedInj.isHigmanProjective_of_coprime_oai {n : ℕ} {Q : Subgroup G} [Finite (G ⧸ Q)]
    {z : G} {m : ℕ} {A : DiscreteModule R G} (hA : A.FiniteKilledFixedInj n Q z m)
    (h_coprime : n.Coprime Q.index) : A.IsHigmanProjective Q :=
  isHigmanProjective_of_coprime_index hA.nsmul_eq_zero h_coprime

/-! ### Dévissage and Sylow subgroups -/

/-! ### Function modules and multiplicative functions -/

end New.DiscreteModule
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.DiscreteModule.FiniteKilledFixedInj.isHigmanProjective_of_coprime_oai := @GRHReadable.New.DiscreteModule.FiniteKilledFixedInj.isHigmanProjective_of_coprime_oai
