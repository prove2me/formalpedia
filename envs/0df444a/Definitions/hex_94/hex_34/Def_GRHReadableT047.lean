-- Prove2me | Definitions.hex_94.hex_34.Def_GRHReadableT047
-- name    : GRHReadableT047
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:16:37.03558+00:00
-- url     : https://prove2.me/theorems/94341869-93c6-5ea4-ae53-e3a3947bd8db
-- title:
--   Definitions bundle GRHReadableT047 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 106 declarations of that development: 18 definitions, 5 instances, 82 theorems and 1 other declaration. The definitions and types are `GRHReadable.New.Core.dyadicDiag`, `GRHReadable.New.Core.frameLattice`, `GRHReadable.New.Core.frameLength`, `GRHReadable.New.Core.profileBases`, `GRHReadable.New.Core.twoAtInfinity`, `GRHReadable.New.Core.unitBoxGL`, `GRHReadable.New.FockDualPair.IsMatchedPair`, `GRHReadable.New.FockDualPair.IsTermwiseHarmonic`, `GRHReadable.New.FockDualPair.fockLaplacian`, `GRHReadable.New.FockDualPair.oscRows`, `GRHReadable.New.FockDualPair.oscRowsUnit`, `GRHReadable.New.FockDualPair.polarisation`, `GRHReadable.New.FockDualPair.relWeight`, `GRHReadable.New.FockDualPair.swap`, `GRHReadable.New.FockDualPair.vacuumWeight`, `GRHReadable.New.QZChar.coprimeOrderSubgroup`, `GRHReadable.New.localSymbols`, `GRHReadable.New.reciprocityChars`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Reduction.FiniteVolume`, `Lib.Adelic.Reduction.FirstMinimumShortBases`, `Lib.Adelic.Reduction.MinkowskiTheorems`, `Lib.ClassField.Global.AlbertBrauerHasseNoether`, `Lib.ClassField.Global.ArtinMap`, `Lib.ClassField.Global.ArtinReciprocity`, `Lib.ClassField.HeckeL.ContinuationAtOne`, `Lib.ClassField.HeckeL.IdelicThetaSum`, `Lib.ClassField.Local.ArtinMap`, `Lib.DiscreteSeries.Theta.FockDualPair`, `Lib.DiscreteSeries.Theta.FockJointHarmonics`, `Lib.General.NumberTheory.CoefficientRings`.
--
--   **Imports.** It imports the bundles `GRHReadableT032`, `GRHReadableT033`, `GRHReadableT034` and `GRHReadableT035` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT062`, `GRHReadableT063`, `GRHReadableT064`, `GRHReadableT065`, `GRHReadableT066`, `GRHReadableT067` and `GRHReadableT075`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_ad.hex_90.Def_GRHReadableT033
import Definitions.hex_98.hex_7a.Def_GRHReadableT034
import Definitions.hex_75.hex_d6.Def_GRHReadableT035

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.MinkowskiTheorems
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

section MinkowskiFirst

open _root_.GRHReadable.Set _root_.Set _root_.ENNReal _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Metric _root_.NumberField _root_.Measure _root_.MeasureTheory.Measure

namespace New

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] (y : GL n (𝔸 E))

/-- Unfolding: the number of rational `ξ` with `y⁻¹ (ξ + x) ∈ S`, integrated over the quotient of
`𝔸 ^ n` by the subgroup `E ^ n = ratVectors E n`, is `|det y| * volume S`. The integral over the
quotient is taken against `quotMeasure`, the measure on `𝔸 ^ n` given by `volume` weighted by a
cutoff for this subgroup; its total mass is the covolume `1`. -/
lemma lintegral_encard_rat_points {S : Set (n → 𝔸 E)} (hS : MeasurableSet S) :
    ENNReal.ofReal (ideleAbs y.det) * volume S =
      ∫⁻ x : n → 𝔸 E, {ξ : n → E |
        y⁻¹.val *ᵥ (toAdele ∘ ξ + x) ∈ S}.encard ∂(ratVectors E n).quotMeasure := by
  -- Unfolding: `(x, ξ) ↦ y⁻¹ (ξ + x)` carries `quotMeasure ⊗ count` to `|det y| • volume`. The
  -- measure of the preimage of `S` is the left side, and by Fubini it is also the right side.
  have h_scale : MeasurePreserving (y⁻¹.1 *ᵥ ·) volume (ENNReal.ofReal (ideleAbs y.det) • volume) :=
    ⟨by fun_prop, (volume_map_mulVec_adele y⁻¹).trans (by simp)⟩
  have h_unfold : MeasurePreserving (fun p : (n → 𝔸 E) × ratVectors E n ↦ y⁻¹.1 *ᵥ (p.2 +ᵥ p.1))
      ((ratVectors E n).quotMeasure.prod count) (ENNReal.ofReal (ideleAbs y.det) • volume) :=
    h_scale.comp measurePreserving_addOrbitMeasure
  rw [← smul_eq_mul, ← Measure.smul_apply, ← h_unfold.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply (h_unfold.measurable hS)]
  refine lintegral_congr fun x ↦ ?_
  -- the fibre over `x` is counted in `ratVectors E n`, the image of `n → E` under `toAdele ∘ ·`
  rw [count_apply .of_discrete]
  let e : (n → E) ≃ ratVectors E n := .ofInjective _ (toAdele (E := E)).injective.comp_left
  exact_mod_cast encard_congr e.subtypeEquivOfSubtype.symm

omit [DecidableEq n] in
/-- The box of radius `r`, the adelic vectors with all entries of absolute value below `r` at the
`f = numInfPlaces E` infinite places and integral at the finite places, has volume
`((r ^ 2 * π * (2 / rd)) ^ f) ^ card n`, where `rd = rootDiscr E` is the root discriminant. -/
lemma volume_pi_ball_prod_integral {r : ℝ} (hr : 0 < r) :
    volume (univ.pi fun _ : n ↦ (ball 0 r ×ˢ Ô E : Set (𝔸 E))) = ENNReal.ofReal
      (((r ^ 2 * Real.pi * (2 / rootDiscr E)) ^ Core.numInfPlaces E) ^ card n) := by
  have h_inf : volume (ball (0 : InfinitePlace E → ℂ) r) =
      ENNReal.ofReal (r ^ 2 * Real.pi) ^ Core.numInfPlaces E := by
    simp [volume_pi, ball_pi _ hr, ofReal_mul (sq_nonneg r), ofReal_pow hr.le, ← NNReal.coe_real_pi]
  have h_entry : volume (ball 0 r ×ˢ Ô E : Set (𝔸 E)) =
      ENNReal.ofReal ((r ^ 2 * Real.pi * (2 / rootDiscr E)) ^ Core.numInfPlaces E) := by
    rw [volume_eq_prod, prod_prod, h_inf, volume_Ô, mul_pow (r ^ 2 * Real.pi), ← inv_div, inv_pow,
      ← volÔ_eq, ← ofReal_pow (by positivity), ofReal_mul (by positivity), ofReal_coe_nnreal]
  rw [volume_pi, pi_pi, h_entry, Finset.prod_const, Finset.card_univ,
    ← ofReal_pow (by positivity [rootDiscr_pos E])]

open _root_.Pointwise in
/-- Minkowski's first theorem with multiplicity: for `y` in `GL n (𝔸 E)`, the adelic absolute value
`|det y|` is at most `(2 rd) ^ (f n)` times the number of `ξ` in `E ^ n` with `y⁻¹ ξ` integral at
the finite places and all its entries of absolute value below `1` at the infinite places. Here
`rd = rootDiscr E` is the root discriminant, `f` the number of infinite places and `n` stands for
`card n`. -/
lemma minkowski_first :
    ENNReal.ofReal (ideleAbs y.det) ≤
      ENNReal.ofReal (((2 * rootDiscr E) ^ Core.numInfPlaces E) ^ card n) *
        {ξ : n → E | ∀ i : n, (y⁻¹.val *ᵥ toAdele ∘ ξ) i ∈ ball 0 1 ×ˢ Ô E}.encard := by
  -- Blichfeldt's argument for the box `S` of radius `1 / 2`: two rational points of a translate of
  -- `y S` differ by a point of `y` times the box of radius `1`.
  let box : Set (𝔸 E) := ball 0 2⁻¹ ×ˢ Ô E
  let S : Set (n → 𝔸 E) := univ.pi fun _ ↦ box
  set N : ℕ∞ := {ξ : n → E | ∀ i : n, (y⁻¹.1 *ᵥ toAdele ∘ ξ) i ∈ ball 0 1 ×ˢ Ô E}.encard
  have h_count (x : n → 𝔸 E) : {ξ : n → E | y⁻¹.1 *ᵥ (toAdele ∘ ξ + x) ∈ S}.encard ≤ N := by
    obtain h_empty | ⟨ξ₀, hξ₀⟩ := {ξ | y⁻¹.1 *ᵥ (toAdele ∘ ξ + x) ∈ S}.eq_empty_or_nonempty
    · simp only [h_empty, encard_empty, zero_le]
    refine encard_le_encard_of_injOn (f := (· - ξ₀)) (fun ξ hξ i ↦ ?_) sub_left_injective.injOn
    simpa [box, mulVec_add, mulVec_sub, ← two_mul] using
      sub_mem_sub (hξ i (mem_univ i)) (hξ₀ i (mem_univ i))
  -- Averaging the count over the translates gives `|det y| vol S`.
  have h_mean : .ofReal (ideleAbs y.det) * volume S ≤ (N : ℝ≥0∞) := by
    rw [lintegral_encard_rat_points y (.univ_pi fun _ ↦ (isOpen_ball.prod isOpen_Ô).measurableSet)]
    exact lintegral_le_const (.of_forall fun x ↦ mod_cast h_count x)
  -- It remains to see `1 ≤ ((2 rd) ^ f) ^ n * vol S`, and the right side is `π ^ (f n)`.
  set c : ℝ := ((2 * rootDiscr E) ^ Core.numInfPlaces E) ^ card n with hc
  have h_base : 2 * rootDiscr E * (2⁻¹ ^ 2 * Real.pi * (2 / rootDiscr E)) = Real.pi := by
    field [(rootDiscr_pos E).ne']
  have h_vol : 1 ≤ ENNReal.ofReal c * volume S := by
    rw [volume_pi_ball_prod_integral (by positivity),
      ← ofReal_mul (by positivity [rootDiscr_pos E]), hc, ← mul_pow, ← mul_pow, h_base,
      one_le_ofReal]
    exact one_le_pow₀ (one_le_pow₀ (by linarith [Real.two_le_pi]))
  calc _ ≤ ENNReal.ofReal c * volume S * ENNReal.ofReal (ideleAbs y.det) :=
        le_mul_of_one_le_left' h_vol
    _ ≤ ENNReal.ofReal c * N := by grw [mul_assoc, mul_comm (volume S), h_mean]

/-- Minkowski's first theorem: if `|det y| > (2 * rootDiscr E) ^ (f * n)`, with `f` the number of
infinite places, some nonzero rational `ξ` has `y⁻¹ ξ` integral at the finite places and all
its entries of absolute value `< 1` at the infinite places. -/
lemma exists_ne_zero_inv_mulVec_mem
    (h_det : ((2 * rootDiscr E) ^ Core.numInfPlaces E) ^ card n < ideleAbs y.det) :
    ∃ ξ : n → E, (∀ i : n, (y⁻¹.val *ᵥ toAdele ∘ ξ) i ∈ ball 0 1 ×ˢ Ô E) ∧ ξ ≠ 0 := by
  -- more than one rational `ξ` has `y⁻¹ ξ` in the box, so one of them is not zero
  have h_count : 1 < {ξ : n → E | ∀ i : n, (y⁻¹.1 *ᵥ toAdele ∘ ξ) i ∈ ball 0 1 ×ˢ Ô E}.encard :=
    mod_cast one_lt_of_lt_mul_right (α := ℝ≥0∞)
      (((ofReal_lt_ofReal_iff ideleAbs_pos).2 h_det).trans_le (minkowski_first y))
  exact exists_ne_of_one_lt_encard h_count 0

end New

end MinkowskiFirst

/-! ## Minkowski's second theorem and counts of rational points in boxes -/

section MinkowskiSecond

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Prod _root_.Complex _root_.Int _root_.Finset.Int _root_.GRHReadable.Matrix _root_.Matrix _root_.Int.Matrix _root_.Real _root_.GRHReadable.Function _root_.Function _root_.Metric

namespace New.Core

variable (E : Type _) [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]

/-! ### Isometries, determinants and powers of two at infinity -/

/-- The idele of `E` that is `2` at all infinite places and `1` at the finite places. -/
def twoAtInfinity (E : Type _) [Field E] [NumberField E] : (𝔸 E)ˣ :=
  Units.map ⟨⟨fun z : ℂ ↦ (fun _ ↦ z, 1), rfl⟩, by aesop⟩ (Units.mk0 2 (by simp))

variable {E}

/-- A matrix `Q` with orthonormal columns, that is `Qᴴ * Q = 1`, preserves the sum of the squared
absolute values of the entries of a vector. -/
lemma sum_norm_sq_mulVec_of_isometry {m : Type*} [Fintype m] {Q : Matrix m n ℂ} (hQ : Qᴴ * Q = 1)
    (v : n → ℂ) : ∑ i : m, ‖(Q *ᵥ v) i‖ ^ 2 = ∑ i : n, ‖v i‖ ^ 2 := by
  have h_inner : star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ, one_mulVec]
  simpa [dotProduct, ← ofReal_inj, ← conj_mul'] using h_inner

/-- The adelic absolute value of the determinant of the adelic matrix with components `a w` at the
infinite places `w` and finite part `b` (`mkAdelicGL`) is the product of the `‖det (a w)‖ ^ 2` and
of the absolute value `finIdeleAbs` of the finite idele `det b`. -/
lemma ideleAbs_det_mkAdelicGL (a : InfinitePlace E → GL n ℂ) (b : GL n (𝔸f E)) :
    ideleAbs (mkAdelicGL (a, b)).det =
      (∏ w : InfinitePlace E, ‖(a w).val.det‖ ^ 2) * finIdeleAbs b.det := by
  simp [finIdeleAbs, ideleAbs, det_apply, fst_sum, fst_prod, snd_sum, snd_prod]

/-- For an integer vector `x`, the diagonal adelic matrix whose `i`-th entry is `2 ^ x i` at the
infinite places and `1` at the finite places. -/
def dyadicDiag {E : Type _} [Field E] [NumberField E]
    (x : n → ℤ) : GL n (𝔸 E) := diagGL fun i : n ↦ twoAtInfinity E ^ x i

/-- The set of `Y` in `GL n E` with `y⁻¹ Y D⁻¹` in `M`, where `D = dyadicDiag x` is diagonal with
entries `2 ^ x i` at infinity and `1` at the finite places. -/
def profileBases (M : Set (GL n (𝔸 E))) (x : n → ℤ) (y : GL n (𝔸 E)) : Set (GL n E) :=
  {Y : GL n E | y⁻¹ * Y.map toAdele * (dyadicDiag x)⁻¹ ∈ M}

/-- The adeles with components of absolute value at most `r` (by default `1`) at the infinite places
and integral at the finite places form a compact set. -/
lemma isCompact_closedBall_prod_integral (r : ℝ := 1) :
    IsCompact (closedBall 0 r ×ˢ Ô E : Set (𝔸 E)) :=
  (isCompact_closedBall 0 r).prod isCompact_Ô

/-- The matrix `dyadicDiag x`, with diagonal entries `2 ^ x i` at the infinite places and `1` at
the finite ones, has determinant of adelic absolute value `(2 ^ (2 f)) ^ ∑ i, x i`, with `f` the
number of infinite places. -/
lemma ideleAbs_det_dyadicDiag (x : n → ℤ) :
    ideleAbs (dyadicDiag x : GL n (𝔸 E)).det = (2 ^ (2 * numInfPlaces E)) ^ ∑ i : n, x i := by
  have h_two : ideleAbs (twoAtInfinity E) = 2 ^ (2 * numInfPlaces E) := by
    simp [ideleAbs, twoAtInfinity, pow_mul]
  have h_det : (dyadicDiag x : GL n (𝔸 E)).det = ∏ i : n, twoAtInfinity E ^ x i :=
    Units.ext (by simp [dyadicDiag, diagGL])
  simp [h_det, h_two, DiscreteSeries.zpow_sum_of_ne_zero]

/-- The matrix `dyadicDiag x` for natural exponents `x i` has determinant of adelic absolute value
`((2 ^ f) ^ ∑ i, x i) ^ 2`, with `f` the number of infinite places. -/
lemma ideleAbs_det_dyadicDiag_natCast (x : n → ℕ) :
    ideleAbs (dyadicDiag fun i : n ↦ (x i : ℤ) : GL n (𝔸 E)).det =
      ((2 ^ numInfPlaces E) ^ ∑ i : n, x i) ^ 2 := by
  rw [ideleAbs_det_dyadicDiag, ← Nat.cast_sum, zpow_natCast]
  ring

/-- The inverse of `dyadicDiag x` multiplies the `i`-th entry of an adelic vector by
`twoAtInfinity E ^ (-x i)`. -/
lemma dyadicDiag_inv_mulVec_apply (x : n → ℤ) (v : n → 𝔸 E) (i : n) :
    ((dyadicDiag x)⁻¹.val *ᵥ v) i = (twoAtInfinity E ^ (-x i)).val * v i := by
  simp [dyadicDiag, diagGL, mulVec_diagonal, ← map_inv, -map_zpow]

/-! ### Successive minima -/

/-- A real function `len` attains its minimum on a nonempty set `S` that has only finitely many
points below each bound. -/
lemma exists_min_of_finite_le {V : Type*} {S : Set V} (len : V → ℝ)
    (h_finite : ∀ r : ℝ, {v ∈ S | len v ≤ r}.Finite) (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, len v ≤ len u := by
  obtain ⟨v₀, hv₀⟩ := hS
  obtain ⟨v, hv, hv_least⟩ :=
    Set.exists_min_image {u ∈ S | len u ≤ len v₀} len (h_finite _) ⟨v₀, hv₀, le_rfl⟩
  exact ⟨v, hv.1, by grind⟩

/-- Successive minima. Let `L` be a spanning set of a vector space `V` with finitely many vectors
below each bound for the length `len`. For `k` at most the dimension of `V` there are `k`
independent vectors in `L`, each of least length among the vectors of `L` outside the span of the
earlier ones. -/
lemma exists_successive_minima {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {L : Set V}
    (h_span : Submodule.span K L = ⊤) (len : V → ℝ)
    (h_finite : ∀ r : ℝ, {v ∈ L | len v ≤ r}.Finite) {k : ℕ} (hk : k ≤ Module.finrank K V) :
    ∃ y : Fin k → V,
      (∀ j : Fin k, y j ∈ L) ∧
      LinearIndependent K y ∧
      ∀ j : Fin k, ∀ v ∈ L, v ∉ Submodule.span K (y '' Set.Iio j) → len (y j) ≤ len v := by
  induction k with
  | zero => exact ⟨Fin.elim0, by simp, linearIndependent_empty_type, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy_mem, hy_indep, hy_least⟩ := ih (Nat.le_of_succ_le hk)
    -- Fewer vectors than the dimension do not span, so part of `L` lies outside their span.
    have h_lt : Submodule.span K (Set.range y) < ⊤ :=
      Submodule.lt_top_of_finrank_lt_finrank (by simpa [finrank_span_eq_card hy_indep] using hk)
    have h_nonempty : (L \ Submodule.span K (Set.range y)).Nonempty :=
      Set.sdiff_nonempty.2 fun h_le ↦ h_lt.not_ge (h_span.ge.trans (Submodule.span_le.2 h_le))
    -- Take `v` of least length among such vectors.
    obtain ⟨v, ⟨hv_mem, hv_out⟩, hv_least⟩ :=
      exists_min_of_finite_le len (fun r ↦ (h_finite r).subset (by grind)) h_nonempty
    have h_image (S : Set (Fin k)) :
        (Fin.snoc y v : Fin (k + 1) → V) '' (Fin.castSucc '' S) = y '' S := by
      simp [Set.image_image]
    refine ⟨Fin.snoc y v, by simp [Fin.forall_fin_succ', hy_mem, hv_mem],
      linearIndependent_finSnoc.2 ⟨hy_indep, hv_out⟩, fun j ↦ ?_⟩
    induction j using Fin.lastCases with
    | last =>
      have h_last : Set.Iio (Fin.last k) = Fin.castSucc '' Set.univ := by
        simp [Set.ext_iff, Fin.lt_def]
      rw [h_last, h_image, Set.image_univ, Fin.snoc_last]
      exact fun u hu_mem hu_out ↦ hv_least u ⟨hu_mem, hu_out⟩
    | cast j => simpa [← Fin.image_castSucc_Iio, h_image] using hy_least j

/-- The lattice `E ^ n ∩ z_f Ô ^ n` of an adelic frame `z`: the rational vectors `ξ` such that
`z⁻¹ ξ` is integral at the finite places. -/
def frameLattice (z : GL n (𝔸 E)) : Set (n → E) :=
  {ξ : n → E | ∀ i : n, ((z⁻¹.val *ᵥ toAdele ∘ ξ) i).2 ∈ Ô E}

/-- The length of a rational vector `ξ` at an adelic frame `z`: the Euclidean norm of the
coordinates of `z⁻¹ ξ` at all infinite places together. -/
def frameLength (z : GL n (𝔸 E)) (ξ : n → E) : ℝ :=
  ‖WithLp.toLp 2 fun p : InfinitePlace E × n ↦ ((z⁻¹.val *ᵥ toAdele ∘ ξ) p.2).1 p.1‖

/-- Each coordinate of `z⁻¹ ξ` at an infinite place `w` has absolute value at most the length
`frameLength z ξ`, the Euclidean norm of all these coordinates together. -/
lemma norm_apply_le_frameLength (z : GL n (𝔸 E)) (ξ : n → E) (w : InfinitePlace E) (i : n) :
    ‖((z⁻¹.val *ᵥ toAdele ∘ ξ) i).1 w‖ ≤ frameLength z ξ :=
  PiLp.norm_apply_le
    (WithLp.toLp 2 fun p : InfinitePlace E × n ↦ ((z⁻¹.val *ᵥ toAdele ∘ ξ) p.2).1 p.1) (w, i)

/-- The lattice `frameLattice z` of the rational `ξ` with `z⁻¹ ξ` integral at the finite places
spans `E ^ n` over `E`. -/
lemma span_frameLattice (z : GL n (𝔸 E)) : Submodule.span E (frameLattice z) = ⊤ := by
  -- A multiple `N • ξ` that clears the denominators of `z⁻¹ ξ` lies in the lattice.
  refine top_unique fun ξ _ ↦ ?_
  obtain ⟨N, hN, h_integral⟩ :=
    exists_forall_mul_mem_Ô fun i : n ↦ ((z⁻¹.val *ᵥ toAdele ∘ ξ) i).2
  have h_mem : (N : E) • ξ ∈ frameLattice z := fun i ↦ by
    simpa [show toAdele ∘ ((N : E) • ξ) = (N : 𝔸 E) • toAdele ∘ ξ from funext fun j ↦ by simp,
      mulVec_smul] using h_integral i
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hN)).1 (Submodule.subset_span h_mem)

/-- Only finitely many vectors of the lattice `frameLattice z` have length `frameLength z` at most
`r`, that length being the Euclidean norm of `z⁻¹ ξ` at all infinite places together. -/
lemma finite_frameLattice_of_frameLength_le (z : GL n (𝔸 E)) (r : ℝ) :
    {ξ ∈ frameLattice z | frameLength z ξ ≤ r}.Finite := by
  -- These vectors lie in `z` times a compact box, and `E ^ n` is a lattice in the adelic vectors.
  have h_finite : {ξ : n → E | toAdele ∘ ξ ∈
      z.val.mulVec '' Set.univ.pi fun _ ↦ closedBall 0 r ×ˢ Ô E}.Finite :=
    isCovolOneLattice_ratVectors.finite_preimage
      ((isCompact_univ_pi fun _ ↦ isCompact_closedBall_prod_integral r).image (by fun_prop))
  refine h_finite.subset fun ξ ⟨h_integral, h_le⟩ ↦
    ⟨z⁻¹.val *ᵥ toAdele ∘ ξ, fun i _ ↦ ⟨?_, h_integral i⟩, by simp⟩
  exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonempty _).2 fun w ↦
    (norm_apply_le_frameLength z ξ w i).trans h_le)

/-- A nonzero rational vector `ξ` has positive length `frameLength z ξ`, the Euclidean norm of
`z⁻¹ ξ` at all infinite places together. -/
lemma frameLength_pos (z : GL n (𝔸 E)) {ξ : n → E} (hξ : ξ ≠ 0) : 0 < frameLength z ξ := by
  -- If the length vanishes, so does `ξ = z (z⁻¹ ξ)` at the infinite places.
  refine lt_of_not_ge fun h_le ↦ hξ (funext fun i ↦ ?_)
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  have h_coord (j : n) : ((z⁻¹.val *ᵥ toAdele ∘ ξ) j).1 w = 0 :=
    norm_le_zero_iff.1 ((norm_apply_le_frameLength z ξ w j).trans h_le)
  have h_frame : ((z.val *ᵥ z⁻¹.val *ᵥ toAdele ∘ ξ) i).1 w = 0 := by
    rw [mulVec, dotProduct, fst_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [-coe_units_inv, h_coord j]
  simpa using h_frame

/-- Let `b` be triangular for the weight `wt` (`b k l = 0` if `wt l < wt k`) and `X * b` unitary, so
that `b⁻¹ c` gives the coordinates of `X c` in the orthonormal basis formed by the columns of
`X * b`. If `c` vanishes at the weights above `wt j` and the coordinates of weight at most `wt j`
have absolute value below `ρ > 0`, then the squared Euclidean norm of `X c` is below
`card n * ρ ^ 2`. -/
lemma sum_norm_sq_mulVec_lt_of_blockTriangular [Nonempty n] {ι : Type*} [LinearOrder ι]
    {wt : n → ι} {X : Matrix n n ℂ} {b : GL n ℂ} (b_tri : b.val.BlockTriangular wt)
    (b_orth : (X * b.val)ᴴ * (X * b.val) = 1) {c : n → ℂ} {j : n}
    (h_last : ∀ k : n, c k ≠ 0 → wt k ≤ wt j) {ρ : ℝ} (hρ : 0 < ρ)
    (h_box : ∀ l : n, wt l ≤ wt j → ‖(b⁻¹.val *ᵥ c) l‖ < ρ) :
    ∑ i : n, ‖(X *ᵥ c) i‖ ^ 2 < Fintype.card n * ρ ^ 2 := by
  -- The coordinates after `j` vanish, because `b⁻¹` is triangular.
  have coord_lt (l : n) : ‖(b⁻¹.val *ᵥ c) l‖ < ρ := by
    rcases le_or_gt (wt l) (wt j) with h_le | h_gt
    · exact h_box l h_le
    have h_zero : (b⁻¹.val *ᵥ c) l = 0 := Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : c k = 0
      · simp [hk]
      · simp [blockTriangular_inv_of_blockTriangular b_tri ((h_last k hk).trans_lt h_gt)]
    rwa [h_zero, norm_zero]
  calc ∑ i : n, ‖(X *ᵥ c) i‖ ^ 2 = ∑ i : n, ‖((X * b.val) *ᵥ b⁻¹.val *ᵥ c) i‖ ^ 2 := by
        rw [mulVec_mulVec, Units.mul_inv_cancel_right]
    _ = ∑ l : n, ‖(b⁻¹.val *ᵥ c) l‖ ^ 2 := sum_norm_sq_mulVec_of_isometry b_orth _
    _ < ∑ _ : n, ρ ^ 2 := sum_lt_sum_of_nonempty univ_nonempty fun l _ ↦
        pow_lt_pow_left₀ (coord_lt l) (norm_nonneg _) two_ne_zero
    _ = Fintype.card n * ρ ^ 2 := by simp

/-- The square of the length `frameLength z ξ` is the sum over the infinite places `w` of the
squared Euclidean norm of `z_w⁻¹ ξ_w`, where `z_w` is the component of `z` at `w` and `ξ_w` the
image of `ξ` under the embedding `Φ w`. -/
lemma frameLength_sq (z : GL n (𝔸 E)) (ξ : n → E) :
    frameLength z ξ ^ 2 = ∑ w : InfinitePlace E, ∑ i : n,
      ‖((z.map (evalInf w))⁻¹.val *ᵥ fun k : n ↦ Φ w (ξ k)) i‖ ^ 2 := by
  -- the component at `w` of `z⁻¹ ξ` is `z_w⁻¹ ξ_w`, as `evalInf w` is a ring homomorphism
  have h_coord (w : InfinitePlace E) (i : n) : ((z⁻¹.val *ᵥ toAdele ∘ ξ) i).1 w =
      ((z.map (evalInf w))⁻¹.val *ᵥ fun k : n ↦ Φ w (ξ k)) i := by
    rw [← map_inv]
    exact RingHom.map_mulVec (evalInf w) z⁻¹.val (toAdele ∘ ξ) i
  simp only [frameLength, PiLp.norm_sq_eq_of_L2, sum_prod_type, h_coord]

/-- At each infinite place `w` let `b w` be triangular for the weight `wt` and make the columns of
`g_w⁻¹ * b w` orthonormal, with `g_w` the component of `g` at `w`. Let the rational vector `c`
vanish at the weights above `wt j`. If at every `w` the coordinates of `(b w)⁻¹ c` of weight at
most `wt j` have absolute value below `ρ > 0`, then the length `frameLength g c` (the Euclidean norm
of `g⁻¹ c` at infinity) has square below `f * card n * ρ ^ 2`, with `f` the number of infinite
places. -/
lemma frameLength_sq_lt_of_blockTriangular [Nonempty n] (g : GL n (𝔸 E)) {ι : Type*}
    [LinearOrder ι] {wt : n → ι} {b : InfinitePlace E → GL n ℂ}
    (b_tri : ∀ w : InfinitePlace E, (b w).val.BlockTriangular wt)
    (b_orth : ∀ w : InfinitePlace E,
      ((g.map (evalInf w))⁻¹.val * (b w).val)ᴴ * ((g.map (evalInf w))⁻¹.val * (b w).val) = 1)
    {c : n → E} {j : n} (h_last : ∀ k : n, c k ≠ 0 → wt k ≤ wt j) {ρ : ℝ} (hρ : 0 < ρ)
    (h_box : ∀ (w : InfinitePlace E) (l : n), wt l ≤ wt j →
      ‖((b w)⁻¹.val *ᵥ fun k : n ↦ Φ w (c k)) l‖ < ρ) :
    frameLength g c ^ 2 < numInfPlaces E * Fintype.card n * ρ ^ 2 :=
  calc frameLength g c ^ 2
      = ∑ w : InfinitePlace E, ∑ i : n,
          ‖((g.map (evalInf w))⁻¹.val *ᵥ fun k : n ↦ Φ w (c k)) i‖ ^ 2 := frameLength_sq g c
    _ < ∑ _ : InfinitePlace E, card n * ρ ^ 2 :=
        sum_lt_sum_of_nonempty univ_nonempty fun w _ ↦
          sum_norm_sq_mulVec_lt_of_blockTriangular (b_tri w) (b_orth w)
            (fun k hk ↦ h_last k (by simpa using hk)) hρ (h_box w)
    _ = numInfPlaces E * Fintype.card n * ρ ^ 2 := by simp [numInfPlaces, mul_assoc]

/-- If the columns of `A⁻¹ * b` are orthonormal, then `det A` and `det b` have the same absolute
value. -/
lemma norm_det_eq_of_orthonormal_inv_mul {A b : GL n ℂ}
    (h_orth : (A⁻¹.val * b.val)ᴴ * (A⁻¹.val * b.val) = 1) : ‖A.val.det‖ = ‖b.val.det‖ := by
  have h_norm : ‖(A⁻¹.val * b.val).det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (det_of_mem_unitary (mem_unitaryGroup_iff'.2 h_orth))
  rw [← A.mul_inv_cancel_left b.val, det_mul, norm_mul, h_norm, mul_one]

/-- If the columns of `A⁻¹ * b` are orthonormal, then `det A` and `det b` have the same squared
absolute value. -/
lemma norm_det_sq_eq_of_orthonormal_inv_mul {A b : GL n ℂ}
    (h_orth : (A⁻¹.val * b.val)ᴴ * (A⁻¹.val * b.val) = 1) :
    ‖A.val.det‖ ^ 2 = ‖b.val.det‖ ^ 2 := by
  rw [norm_det_eq_of_orthonormal_inv_mul h_orth]

/-- Let `b w` make the columns of `g_w⁻¹ * b w` orthonormal at each infinite place `w`, with `g_w`
the component of `g` at `w`, and let `c ^ n * ‖det D‖ ^ 2 = ∏ j, α j ^ 2`. Then
`|det g| * ∏ j, α j ^ (2 f)` is `c ^ (f n)` times the adelic absolute value of the determinant of
the adelic matrix with the components `b w * D` at infinity and the finite part of `g`. Here `f` is
the number of infinite places and `n` stands for `card n`. -/
lemma ideleAbs_det_mul_prod_eq (g : GL n (𝔸 E)) {b : InfinitePlace E → GL n ℂ} (D : GL n ℂ)
    {c : ℝ} {α : n → ℝ}
    (h_orth : ∀ w : InfinitePlace E,
      ((g.map (evalInf w))⁻¹.val * (b w).val)ᴴ * ((g.map (evalInf w))⁻¹.val * (b w).val) = 1)
    (h_det : c ^ card n * ‖D.val.det‖ ^ 2 = ∏ j : n, α j ^ 2) :
    ideleAbs g.det * ∏ j : n, α j ^ (2 * numInfPlaces E) = c ^ (numInfPlaces E * card n) *
      ideleAbs (mkAdelicGL (fun w : InfinitePlace E ↦ b w * D,
        g.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)))).det := by
  let g_inf (w : InfinitePlace E) : GL n ℂ := g.map (evalInf w)
  let g_fin : GL n (𝔸f E) := g.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))
  have g_eq_mk : g = mkAdelicGL (g_inf, g_fin) := Units.ext (Matrix.ext fun i j ↦ rfl)
  have abs_det_g : ideleAbs g.det =
      (∏ w : InfinitePlace E, ‖(b w).val.det‖ ^ 2) * finIdeleAbs g_fin.det := by
    rw [← prod_congr rfl fun w _ ↦ norm_det_sq_eq_of_orthonormal_inv_mul (h_orth w),
      ← ideleAbs_det_mkAdelicGL g_inf g_fin, ← g_eq_mk]
  have abs_det_mul_D : ideleAbs (mkAdelicGL (fun w ↦ b w * D, g_fin)).det =
      (∏ w : InfinitePlace E, ‖(b w).val.det‖ ^ 2) *
        (‖D.val.det‖ ^ 2) ^ numInfPlaces E * finIdeleAbs g_fin.det := by
    simp [ideleAbs_det_mkAdelicGL, mul_pow, prod_mul_distrib, numInfPlaces]
  rw [abs_det_g, abs_det_mul_D]
  simp only [pow_mul, prod_pow, ← h_det]
  ring

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

/-! ### Counting rational points -/

/-- The sum over all tuples `x : n → α` of the product of the `f (x i)` is at most the product over
`n` of the sums of `f`. -/
lemma tsum_prod_le_prod_tsum {α : Type*} (f : α → ℝ≥0∞) :
    ∑' x : n → α, ∏ i : n, f (x i) ≤ ∏ _ : n, tsum f := by
  classical
  refine tsum_le_of_sum_le' bot_le fun s ↦ ?_
  -- a finite set of tuples lies in the product of its projections, over which the sum factors
  have h_sub : s ⊆ piFinset (fun i ↦ s.image (eval i)) := fun x hx ↦
    mem_piFinset.2 fun i ↦ mem_image_of_mem (eval i) hx
  grw [h_sub, ← prod_univ_sum, ENNReal.sum_le_tsum]

open _root_.Pointwise in
/-- Let `box` be the set of adelic vectors with entries of size at most `1` at infinity and
integral at the finite places, and let `t = twoAtInfinity E` be the idele that is `2` at infinity
and `1` at the finite places. If the vector of the `t ^ (-x i) * u i` lies in `B` and `v` lies in
`F`, then `u + v` multiplied by the inverse of the diagonal matrix of the `t ^ max (x i) 0` lies in
`box * B + box * F`. -/
lemma dyadicDiag_toNat_inv_mulVec_add_mem {B F : Set (n → 𝔸 E)} (x : n → ℤ) {u v : n → 𝔸 E}
    (hu : (fun i : n ↦ (twoAtInfinity E ^ (-x i)).val * u i) ∈ B) (hv : v ∈ F) :
    (dyadicDiag fun i : n ↦ ((x i).toNat : ℤ))⁻¹.val *ᵥ (u + v) ∈
      (univ.pi fun _ : n ↦ (closedBall 0 1 ×ˢ Ô E : Set (𝔸 E))) * B +
        (univ.pi fun _ : n ↦ (closedBall 0 1 ×ˢ Ô E : Set (𝔸 E))) * F := by
  -- nonpositive powers of `twoAtInfinity E` lie in the box, and `-x⁺ = (-x⁺ + x) - x`
  set box : Set (n → 𝔸 E) := univ.pi fun _ ↦ closedBall 0 1 ×ˢ Ô E
  have pow_mem (m : n → ℤ) (hm : m ≤ 0) : (fun i ↦ (twoAtInfinity E ^ m i).val) ∈ box := by
    simpa [box, field, twoAtInfinity, ← map_zpow, Pi.le_def] using hm
  have h_eq : (dyadicDiag fun i ↦ ((x i).toNat : ℤ))⁻¹.val *ᵥ (u + v) =
      (fun i ↦ (twoAtInfinity E ^ (-x⁺ + x) i).val) *
          (fun i ↦ (twoAtInfinity E ^ (-x i)).val * u i) +
        (fun i ↦ (twoAtInfinity E ^ (-x⁺) i).val) * v := by
    ext1 i
    simp only [dyadicDiag_inv_mulVec_apply, show ((x i).toNat : ℤ) = x⁺ i by simp [posPart],
      Pi.add_apply, Pi.mul_apply, Pi.neg_apply, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add,
      add_neg_cancel_right, mul_add]
  rw [h_eq]
  exact Set.add_mem_add (Set.mul_mem_mul (pow_mem _ (neg_add_nonpos_iff.2 (le_posPart x))) hu)
    (Set.mul_mem_mul (pow_mem _ (neg_nonpos.2 (posPart_nonneg x))) hv)

open _root_.Pointwise in
/-- Counting rational points in a box. For a compact set `B` of adelic vectors there is a finite `C`
with the following property. For every `x : n → ℤ`, let `f a` (`a ∈ S`) be a family of distinct
rational vectors such that the vector with entries `twoAtInfinity E ^ (-x i) * f a i` lies in `B`
for every `a`, where `twoAtInfinity E` is the idele that is `2` at infinity and `1` at the finite
places. Then the family has at most `C * ((2 ^ r) ^ ∑ i, max (x i) 0) ^ 2` members, with
`r = numInfPlaces E` the number of infinite places. -/
lemma encard_le_of_dyadic_box {α : Type*} {B : Set (n → 𝔸 E)} (hB : IsCompact B) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (x : n → ℤ) {S : Set α} (f : α → n → E),
        (h_inj : InjOn f S) →
        (h_mem : ∀ a ∈ S, (fun i : n ↦ (twoAtInfinity E ^ (-x i)).val * toAdele (f a i)) ∈ B) →
        S.encard ≤ C * ENNReal.ofReal (((2 ^ numInfPlaces E) ^ ∑ i : n, (x i).toNat) ^ 2) := by
  -- Let `F` be a compact set into which every `v` is moved by a rational vector. Translate the
  -- points `f a` so that all land in `D K`, with `K = box * B + box * F` and `D = dyadicDiag x⁺`,
  -- and count the rational points there on average (`lintegral_encard_rat_points`).
  obtain ⟨F, hF, h_move⟩ := IsCovolOneLattice.exists_compact_cover (ratVectors E n)
  let box : Set (n → 𝔸 E) := univ.pi fun _ ↦ closedBall 0 1 ×ˢ Ô E
  let K : Set (n → 𝔸 E) := box * B + box * F
  have hK : IsCompact K :=
    have h_box := isCompact_univ_pi fun _ ↦ isCompact_closedBall_prod_integral
    (h_box.mul hB).add (h_box.mul hF)
  refine ⟨volume K, hK.measure_ne_top, fun x S f h_inj h_mem ↦ ?_⟩
  let D : GL n (𝔸 E) := dyadicDiag fun i ↦ ((x i).toNat : ℤ)
  -- for each shift `v`, add to the points `f a` the rational vector `ξ` that moves `v` into `F`
  have h_count (v : n → 𝔸 E) :
      S.encard ≤ {η : n → E | D⁻¹.val *ᵥ (toAdele ∘ η + v) ∈ K}.encard := by
    obtain ⟨r, ⟨ξ, rfl⟩, hξ : toAdele ∘ ξ + v ∈ F⟩ := h_move v
    refine encard_le_encard_of_injOn (f := fun a ↦ f a + ξ) (fun a ha ↦ ?_)
      ((add_left_injective ξ).comp_injOn h_inj)
    have h_add : toAdele ∘ (f a + ξ) + v = toAdele ∘ f a + (toAdele ∘ ξ + v) := by
      simp [add_assoc]
    rw [mem_ofPred_eq, h_add]
    exact dyadicDiag_toNat_inv_mulVec_add_mem x (h_mem a ha) hξ
  -- the mean of these counts over `v` is `|det D| * volume K`
  rw [mul_comm (volume K), ← ideleAbs_det_dyadicDiag_natCast,
    lintegral_encard_rat_points D hK.measurableSet]
  exact (le_iInf fun v ↦ mod_cast h_count v).trans (iInf_le_lintegral _)

end New.Core

end MinkowskiSecond

/-! ## Rational elements scaled into a compact set of adeles -/

open _root_.Pointwise in
/-- For a compact set `B` of adeles there is an integer `c` such that, for every integer `e < c`, an
element `a` of `E` (embedded diagonally by `toAdele`) that lies in `B` after multiplication by
`2 ^ (-e)` at the infinite places, that is by `twoAtInfinity E ^ (-e)`, is zero. -/
lemma New.Core.exists_eq_zero_of_zpow_mul_mem {E : Type*} [Field E] [CMType E] {B : Set (𝔸 E)}
    (hB : IsCompact B) :
    ∃ c : ℤ, ∀ e : ℤ, e < c → ∀ {a : E},
      (twoAtInfinity E ^ (-e)).val * toAdele a ∈ B → a = 0 := by
  -- The set `F` of rational points of `box * B` is finite, so some `N : ℕ` is not a quotient of two
  -- of its elements. But for `e < -N` both `N * a` and `a` lie in `F`, which forces `a = 0`.
  let box : Set (𝔸 E) := Metric.closedBall 0 1 ×ˢ Ô E
  let F : Set E := {x | toAdele x ∈ box * B}
  have F_finite : F.Finite :=
    finite_setOf_toAdele_mem (isCompact_closedBall_prod_integral.mul hB)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : E) ∉ F / F :=
    ((F_finite.div F_finite).preimage_embedding Nat.castEmbedding).exists_notMem
  refine ⟨-N, fun e he a ha ↦ by_contra fun ha_ne ↦ ?_⟩
  have h_multiple (k : ℕ) (hk : k * (2 : ℝ) ^ e ≤ 1) : k * a ∈ F := by
    have h_box : k * (twoAtInfinity E ^ e).val ∈ box := by
      simpa [box, twoAtInfinity, ← map_zpow, Pi.mul_def] using hk
    -- `toAdele (k * a) = (k * 2 ^ e) * (2 ^ (-e) * a)`
    simpa [F, mul_assoc] using Set.mul_mem_mul h_box ha
  have h_scale : (N : ℝ) * 2 ^ e ≤ 2 ^ N * 2 ^ (-N : ℤ) := by
    gcongr
    exacts [mod_cast N.lt_two_pow_self.le, one_le_two]
  have h_one : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by lia)
  have ha_mem : a ∈ F := by simpa using h_multiple 1 (by simpa using h_one)
  exact hN ⟨N * a, h_multiple N (by simpa using h_scale), a, ha_mem,
    mul_div_cancel_right₀ (N : E) ha_ne⟩

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FiniteVolume
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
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

/-- Minkowski's first theorem in rank one. Let `a` be an idele such that `a` times `2 ^ N` at the
infinite places has adelic absolute value greater than `(2 * rootDiscr E) ^ f`, with `rootDiscr E`
the root discriminant of `E`, where `f = numInfPlaces E` is the number of infinite places. Then this
product times some `b` in the closed unit box (absolute value at most `1` at the infinite places, in
the ring `Ô E` of integral finite adeles at the finite places) is a non-zero element `ξ` of `E`. -/
lemma exists_mul_twoAtInfinity_pow_mul_eq_toAdele {a : (𝔸 E)ˣ} {N : ℕ}
    (h_lt : (2 * NumberField.rootDiscr E) ^ numInfPlaces E <
      ideleAbs a * (2 ^ (2 * numInfPlaces E)) ^ N) :
    ∃ ξ : E, ξ ≠ 0 ∧ ∃ b ∈ (Metric.closedBall 0 1 ×ˢ Ô E : Set (𝔸 E)),
      a.val * (twoAtInfinity E ^ N).val * b = toAdele ξ := by
  let y : GL (Fin 1) (𝔸 E) := .scalar (Fin 1) a * dyadicDiag fun _ ↦ (N : ℤ)
  obtain ⟨ξ, h_box, hξ⟩ :=
    exists_ne_zero_inv_mulVec_mem y (by simpa [y, ideleAbs_det_dyadicDiag] using h_lt)
  obtain ⟨h_ball, h_integral⟩ := h_box 0
  refine ⟨ξ 0, by simpa [funext_iff] using hξ, (y⁻¹.val *ᵥ toAdele ∘ ξ) 0,
    ⟨Metric.ball_subset_closedBall h_ball, h_integral⟩, ?_⟩
  simp [y, dyadicDiag, mul_assoc]

open _root_.Pointwise in
/-- For a compact set `M` of adelic `n × n` matrices and `c > 0`, the invertible matrices `A` that
lie in `M` and whose determinant has adelic absolute value `ideleAbs A.det` at least `c` form a
compact subset of `GL n (𝔸 E)`, where `𝔸 E` is the ring of adeles of `E`. -/
lemma isCompact_setOf_le_ideleAbs_det {M : Set (Matrix n n (𝔸 E))} (hM : IsCompact M) {c : ℝ}
    (hc : 0 < c) : IsCompact {A : GL n (𝔸 E) | A.val ∈ M ∧ c ≤ ideleAbs A.det} := by
  -- Take `N` so large that Minkowski's theorem in rank one applies to `det A * 2 ^ N`. It gives a
  -- rational `ξ ≠ 0` with `ξ / (det A * 2 ^ N)` in the unit box `B`. As `det A` is bounded, `ξ`
  -- lies in a finite set `F`; so `(det A)⁻¹` is bounded, and then `A⁻¹` by the adjugate formula.
  obtain ⟨N, hN⟩ : ∃ N : ℕ,
      (2 * NumberField.rootDiscr E) ^ numInfPlaces E / c < (2 ^ (2 * numInfPlaces E)) ^ N :=
    pow_unbounded_of_one_lt _ (by simp [one_lt_pow₀])
  let t : 𝔸 E := (twoAtInfinity E ^ N).val
  let B : Set (𝔸 E) := Metric.closedBall 0 1 ×ˢ Ô E
  have hB : IsCompact B := isCompact_closedBall_prod_integral
  let F : Set E := {ξ | toAdele ξ ∈ (fun A ↦ det A * t) '' M * B}
  have hF : F.Finite := finite_setOf_toAdele_mem ((hM.image_of_continuous fun A ↦ det A * t).mul hB)
  let T : Set (𝔸 E) := B * (fun ξ ↦ toAdele ξ⁻¹) '' F
  -- The set is closed, so it is enough to bound the pairs `(A, A⁻¹)` by a compact set `K`.
  let K : Set (Matrix n n (𝔸 E) × (Matrix n n (𝔸 E))ᵐᵒᵖ) :=
    (fun (A, b) ↦ (A, MulOpposite.op ((t * b) • A.adjugate))) '' M ×ˢ T
  have hK : IsCompact K := (hM.prod (hB.mul (hF.image _).isCompact)).image_of_continuous _
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage hK).of_isClosed_subset
    (.and hM.isClosed.preimage_of_continuous (.preimage_of_continuous isClosed_Ici)) ?_
  rintro (A : GL n (𝔸 E)) ⟨hA, hdet⟩
  have h_lt : (2 * NumberField.rootDiscr E) ^ numInfPlaces E <
      ideleAbs A.det * (2 ^ (2 * numInfPlaces E)) ^ N := by grw [← hdet, ← div_lt_iff₀' hc, hN]
  obtain ⟨ξ, hξ, b, hb, hbξ⟩ : ∃ ξ : E, ξ ≠ 0 ∧ ∃ b ∈ B, A.det.val * t * b = toAdele ξ :=
    exists_mul_twoAtInfinity_pow_mul_eq_toAdele h_lt
  have hξ_mem : ξ ∈ F := mem_mul.2 ⟨A.val.det * t, mem_image_of_mem _ hA, b, hb, hbξ⟩
  have h_det_inv : A.det.val * (t * (b * toAdele ξ⁻¹)) = 1 := by
    rw [← mul_assoc, ← mul_assoc, hbξ, ← map_mul, mul_inv_cancel₀ hξ, map_one]
  have h_inv : A⁻¹.val = (t * (b * toAdele ξ⁻¹)) • A.val.adjugate := by
    rw [coe_units_inv, inv_def, ← GeneralLinearGroup.val_det_apply, Ring.inverse_unit,
      Units.inv_eq_of_mul_eq_one_right h_det_inv]
  exact ⟨(A, b * toAdele ξ⁻¹), ⟨hA, mul_mem_mul hb (mem_image_of_mem _ hξ_mem)⟩,
    Prod.ext rfl (congrArg MulOpposite.op h_inv.symm)⟩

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

section GroupMeasure

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.NumberField

namespace New

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ}

deriving instance MeasurableMul₂, MeasurableInv for G

instance instIsHaarMeasureGVolume : (volume : Measure (G E s)).IsHaarMeasure :=
  have : (volume : Measure (GInf E s)).IsHaarMeasure := pi.isHaarMeasure _
  prod.instIsHaarMeasure volume volume

instance instSFiniteGVolume : SFinite (volume : Measure (G E s)) := inferInstance

end New

end GroupMeasure

/-! ## Finite volume of [G] and integrability of counts of rational matrices -/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Core _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Fintype _root_.GRHReadable.Function _root_.Function

section

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

omit [Fintype n] [DecidableEq n] in
/-- If `θ - star θ` is invertible, then `S + θ • T` determines the hermitian matrices `S`, `T`. -/
lemma Core.eq_of_add_smul_eq_of_hermitian {θ : E} (hθ : IsUnit (θ - star θ))
    {S T S' T' : Matrix n n E} (hS : Sᴴ = S) (hT : Tᴴ = T) (hS' : S'ᴴ = S') (hT' : T'ᴴ = T')
    (h_eq : S + θ • T = S' + θ • T') : (S, T) = (S', T') := by
  -- Subtract the conjugate transpose of the equation and cancel `θ - star θ`.
  have h_star : S + star θ • T = S' + star θ • T' := by
    simpa [hS, hT, hS', hT'] using congrArg conjTranspose h_eq
  have h_sub : (θ - star θ) • T = (θ - star θ) • T' := by
    linear_combination (norm := module) h_eq - h_star
  obtain rfl : T = T' := hθ.smul_left_cancel.1 h_sub
  rw [add_right_cancel h_eq]

/-- The module (adelic absolute value) of the determinant of the point `V.x` of a space is `1`. -/
lemma Space.ideleAbs_det_x : ideleAbs V.x.det = 1 := by
  let J : GL n (𝔸 E) := .map toAdele V.isUnit_J.unit
  -- By `V.gram_point` the matrix `xᴴ J x` is the standard form, whose square is `1`.
  have h_sq : (star V.x * J * V.x) ^ 2 = 1 := Units.ext (by simp [J, sq, star, V.gram_point])
  -- The rational `det J` has module `1` by the product formula, so `|det x| ^ 4 = 1`.
  simpa [J, field, pow_eq_one_iff_of_nonneg] using congrArg (fun g ↦ ideleAbs g.det) h_sq

variable (E n) in
/-- The invertible adelic matrices with entries in the closed unit box (absolute value at most `1`
at the infinite places, integral at the finite places) and determinant of module at least `1`. -/
def Core.unitBoxGL : Set (GL n (𝔸 E)) :=
  {A : GL n (𝔸 E) | A.val ∈ (Metric.closedBall 0 1 ×ˢ Ô E).matrix ∧ 1 ≤ ideleAbs A.det}

lemma Core.isCompact_unitBoxGL : IsCompact (unitBoxGL E n) :=
  isCompact_setOf_le_ideleAbs_det isCompact_closedBall_prod_integral.matrix one_pos

open _root_.Pointwise in
/-- From one basis `Y` of profile `x` one gets many: with `T = ∑ (x i - x j)₊`, the number
`2 ^ (2 * numInfPlaces E * T)` is at most `((2 * rootDiscr E) ^ numInfPlaces E) ^ card (n × n)`
times the number of bases of profile `x` for `M * unitBoxGL E n`. These come from adding to column
`j` of `Y` the columns `i` times integers of `E` of size less than `2 ^ (x j - x i)`. Here
`profileBases M x y` is the set of rational `Y` with `y⁻¹ Y (dyadicDiag x)⁻¹ ∈ M`, where
`dyadicDiag x` is diagonal with entries `2 ^ x i` at infinity and `1` at the finite places.
`numInfPlaces E` is the number of infinite places and `rootDiscr E` the root discriminant.
`unitBoxGL E n` is the set of invertible adelic matrices with entries of absolute value at most `1`
at infinity and integral at the finite places, and determinant of module at least `1`. -/
lemma Core.two_pow_sq_le_encard_profileBases {M : Set (GL n (𝔸 E))} {x : n → ℤ}
    {y : GL n (𝔸 E)} {Y : GL n E} (hY : Y ∈ profileBases M x y) :
    (2 ^ (numInfPlaces E * ∑ p : n × n, (x p.1 - x p.2).toNat)) ^ 2 ≤
      ENNReal.ofReal (((2 * rootDiscr E) ^ numInfPlaces E) ^ card (n × n)) *
        (profileBases (M * unitBoxGL E n) x y).encard := by
  let D : GL (n × n) (𝔸 E) := Core.dyadicDiag fun p ↦ (x p.1 - x p.2).toNat
  let U : Set (n × n → E) := {u | ∀ p, (D⁻¹.val *ᵥ toAdele ∘ u) p ∈ Metric.ball 0 1 ×ˢ Ô E}
  suffices h_sub :
      U ⊆ (fun Z : GL n E ↦ (Y.inv * Z.val - 1).vec) '' profileBases (M * unitBoxGL E n) x y by
    calc
      _ = ENNReal.ofReal (ideleAbs D.det) := by
        simp [D, ideleAbs_det_dyadicDiag_natCast, ← pow_mul, -Int.ofNat_toNat]
      _ ≤ ENNReal.ofReal (((2 * rootDiscr E) ^ numInfPlaces E) ^ card (n × n)) * U.encard :=
        minkowski_first D
      _ ≤ _ := by grw [h_sub, encard_image_le]
  intro u hu
  -- An integer of absolute value less than `1` at all infinite places is zero.
  have u_zero (p : n × n) (h_le : x p.1 ≤ x p.2) : u p = 0 := by
    obtain ⟨h_norm, h_int⟩ : (∀ v : InfinitePlace E, ‖Φ v (u p)‖ < 1) ∧ IsIntegral ℤ (u p) := by
      simpa [h_le, D, Core.dyadicDiag, ← map_inv, pi_norm_lt_iff, mulVec_diagonal] using hu p
    exact eq_zero_of_forall_norm_lt_one h_int h_norm
  -- So `1 + uᵀ` is unitriangular for the order of the `x i`.
  have h_det : (1 + (of u.curry)ᵀ).det = 1 :=
    det_eq_one_of_unitriangular fun i j (h_le : x j ≤ x i) ↦ by simp [u_zero (j, i) h_le]
  let Z : GL n E := .mk'' (1 + (of u.curry)ᵀ) (by simp [h_det])
  -- The conjugate of `Z` by the diagonal matrix of `x` has its entries in the unit box.
  have h_conj : dyadicDiag x * Z.map toAdele * (dyadicDiag x)⁻¹ ∈ unitBoxGL E n := by
    refine ⟨fun i j ↦ ?_, by simp [Z, field]⟩
    have h_box : (D⁻¹.val *ᵥ toAdele ∘ u) (j, i) ∈ Metric.closedBall 0 1 ×ˢ Ô E :=
      prod_mono_left Metric.ball_subset_closedBall (hu (j, i))
    -- The `(i, j)` entry is `1` if `i = j`, is `0` if `x j ≤ x i`, else is the entry of `h_box`.
    obtain rfl | h_ne := eq_or_ne i j
    · simp [Z, Core.dyadicDiag, ← map_inv diagGL, -map_inv, u_zero (i, i) le_rfl]
    obtain h_le | h_le := le_total (x j) (x i)
    · simp [Z, Core.dyadicDiag, ← map_inv diagGL, -map_inv, u_zero (j, i) h_le, h_ne]
    simpa [h_ne, h_le, Z, D, Core.dyadicDiag, ← map_inv diagGL, -map_inv, mul_comm,
      _root_.zpow_sub, mul_assoc, mulVec_diagonal] using h_box
  -- The basis `Y * Z` has profile `x` for `M * unitBoxGL E n`, and `Y⁻¹ * (Y * Z) - 1 = uᵀ`.
  exact ⟨Y * Z, mem_mul.2 ⟨_, hY, _, h_conj, by simp [mul_assoc]⟩, by simp [Z, funext_iff]⟩

omit [DecidableEq n] in
/-- The inequality of exponents behind `Space.lintegral_encard_ne_top`. Write `ν = ∑ (-x i)₊`,
`P = ∑ (x i + x j)₊` and `T = ∑ (x i - x j)₊`. Suppose `|x (σ i) + x i| ≤ B` for a permutation `σ`,
and that `2 m` is less than the number `N` of indices whenever there is at least one index. Then
`4 m ν + 2 P + ∑ |x i| ≤ 4 T + 6 (N + 1) ^ 2 B`. -/
lemma Core.sum_toNat_neg_add_le {m B : ℕ} (h_rank : Nonempty n → 2 * m < card n) {x : n → ℤ}
    {σ : Equiv.Perm n} (h_pair : ∀ i : n, (x (σ i) + x i).natAbs ≤ B) :
    4 * (m * ∑ i : n, (-x i).toNat) + 2 * ∑ i : n, ∑ j : n, (x i + x j).toNat +
      ∑ i : n, (x i).natAbs ≤
      4 * ∑ i : n, ∑ j : n, (x i - x j).toNat + 6 * ((card n + 1) ^ 2 * B) := by
  -- Term by term, `∑ |x i| + 2 N ν + 2 P ≤ 2 ν + 4 T + O(B)`.
  have h_sum : ∑ i, ((x i).natAbs + ∑ j, 2 * ((-x (σ i)).toNat + (x i + x j).toNat)) ≤
      ∑ i, ((-x i).toNat + (-x (σ i)).toNat + B +
        ∑ j, ((x i - x j).toNat + 3 * (x i - x (σ j)).toNat + 5 * B)) := by
    gcongr with i _ j _
    · grind [h_pair i]
    · grind [h_pair i, h_pair j]
  -- The rank condition gives `(2 m + 1) ν ≤ N ν`.
  have h_mul : (2 * m + 1) * ∑ i, (-x i).toNat ≤ card n * ∑ i, (-x i).toNat := by
    simp only [mul_sum]
    exact sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (h_rank ⟨i⟩)
  simp only [sum_add_distrib, mul_add, ← mul_sum, Equiv.sum_comp σ fun i ↦ (-x i).toNat,
    fun i ↦ Equiv.sum_comp σ fun j ↦ (x i - x j).toNat, sum_const, card_univ, smul_eq_mul] at h_sum
  lia

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

/-- Let `M` and `Ω` be compact. There is a finite `C` such that, if `g` lies in the adelic unitary
group `G E s` and `Y` is a rational basis of profile `x` at the moved point `V.x * g`, then at most
`C * 4 ^ (numInfPlaces E * #t * ∑ (-x i)₊)` rational `n × t` matrices `ξ` satisfy
`(V.toRatCoords g)⁻¹ ξ ∈ Ω`, where `V.toRatCoords g = V.x * g * V.x⁻¹` and `numInfPlaces E` is the
number of infinite places. The hypothesis on `Y` means `(V.x * g)⁻¹ Y (dyadicDiag x)⁻¹ ∈ M`, for
the diagonal matrix `dyadicDiag x` with entries `2 ^ x i` at the infinite places and `1` at the
finite ones. -/
lemma Space.exists_encard_le_of_mem_profileBases {t : Type*} [Fintype t] {M : Set (GL n (𝔸 E))}
    (hM : IsCompact M) {Ω : Set (Matrix n t (𝔸 E))} (hΩ : IsCompact Ω) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {g : G E s} {x : n → ℤ} {Y : GL n E}, Y ∈ profileBases M x (V.move g).x →
      {ξ : Matrix n t E | (V.toRatCoords g).val⁻¹.val * ξ.map toAdele ∈ Ω}.encard ≤
        C * (2 ^ (numInfPlaces E * ∑ p : t × n, (-x p.2).toNat)) ^ 2 := by
  classical
  -- Row `i` of `Y⁻¹ ξ` is `2 ^ (-x i)` times row `i` of some `A⁻¹ * V.x⁻¹ * η` with `A ∈ M` and
  -- `η ∈ Ω`; these products lie in a compact set `B`.
  let B : Set (t × n → 𝔸 E) := (fun (A, η) (j, i) ↦ (A.inv * V.x.inv * η) i j) '' M ×ˢ Ω
  have hB : IsCompact B := (hM.prod hΩ).image_of_continuous _
  obtain ⟨C, hC, h_count⟩ := encard_le_of_dyadic_box (α := Matrix n t E) hB
  refine ⟨C, hC, fun {g x Y} hY ↦ ?_⟩
  have h_inj : Injective fun ξ : Matrix n t E ↦ (Y⁻¹.val * ξ).vec :=
    vec_bijective.injective.comp (mul_right_injective_of_invertible Y⁻¹.val)
  refine (h_count (fun p ↦ -x p.2) _ h_inj.injOn fun ξ hξ ↦ ?_).trans_eq (by simp [← pow_mul])
  let A : GL n (𝔸 E) := (V.move g).x⁻¹ * Y.map toAdele * (dyadicDiag x)⁻¹
  let η : Matrix n t (𝔸 E) := (V.toRatCoords g).val⁻¹.val * ξ.map toAdele
  refine ⟨(A, η), ⟨hY, hξ⟩, funext fun p ↦ ?_⟩
  simp [A, η, Core.dyadicDiag, move, toRatCoords, ← Matrix.map_mul, ← map_inv, Matrix.mul_assoc]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FirstMinimumShortBases
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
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

lemma firstMinimum_le {y : n → E} (hy : y ∈ V.baseLattice) (hy_ne : y ≠ 0) :
    V.firstMinimum ≤ ‖V.archCoords y‖ :=
  (le_firstMinimum_iff.mp le_rfl).2 y hy hy_ne

/-- Let the adelic coordinates `V.vecAtPoint ξ` of `ξ` be `N • k` times those of `η` in a second
space `W`. If `N * k` is integral at the finite places (`z.2` is the finite part of an adele `z`,
`Ô E` the ring of integral finite adeles) and `η` lies in the lattice of `W`, then `ξ` lies in the
lattice of `V`. -/
lemma mem_baseLattice_of_vecAtPoint_eq [DecidableEq m] {ξ : n → E}
    {t : m → ℤˣ} {W : Space E m t} {η : m → E} {k : Matrix n m (𝔸 E)} {N : ℕ}
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η)
    (hk_int : ∀ (i : n) (j : m), N * (k i j).2 ∈ Ô E) (hη : η ∈ W.baseLattice) :
    ξ ∈ V.baseLattice := by
  -- A finite coordinate of `ξ` is a sum of products `(N * k i j) * (coordinate of η)` in `Ô E`.
  intro i
  have h_coord : (V.vecAtPoint ξ i).2 = ∑ j : m, N * (k i j).2 * (W.vecAtPoint η j).2 := by
    simp [h_crd, mulVec, dotProduct, mul_sum, mul_assoc, snd_sum]
  rw [h_coord]
  exact sum_mem fun j _ ↦ mul_mem (hk_int i j) (hη j)

/-- Let the adelic coordinates `V.vecAtPoint ξ` of `ξ` be `N • k` times those of `η` in a second
space `W`, with `k` of operator norm at most `c` at each infinite place `w` (`z.1 w` is the
component at `w` of an adele `z`). Then the length `‖V.archCoords ξ‖` is at most `N * c` times the
length of `η` in `W`. -/
lemma norm_archCoords_le_of_vecAtPoint_eq [DecidableEq m] {ξ : n → E}
    {t : m → ℤˣ} {W : Space E m t} {η : m → E} {k : Matrix n m (𝔸 E)} {N : ℕ} {c : ℝ}
    (hk_norm : ∀ w : NumberField.InfinitePlace E, ‖k.map fun a : 𝔸 E ↦ a.1 w‖ ≤ c)
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η) :
    ‖V.archCoords ξ‖ ≤ N * c * ‖W.archCoords η‖ := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hk_norm Classical.ofNonempty)
  -- At each infinite place, `‖k v‖ ≤ ‖k‖ * ‖v‖` for the operator norm.
  have h_place (w : NumberField.InfinitePlace E) :
      ∑ i, ‖(V.vecAtPoint ξ i).1 w‖ ^ 2 ≤ N ^ 2 * c ^ 2 * ∑ j, ‖(W.vecAtPoint η j).1 w‖ ^ 2 := by
    let A : Matrix n m ℂ := k.map fun a : 𝔸 E ↦ a.1 w
    let v : EuclideanSpace ℂ m := .toLp 2 fun j ↦ (W.vecAtPoint η j).1 w
    calc ∑ i, ‖(V.vecAtPoint ξ i).1 w‖ ^ 2
      _ = N ^ 2 * ‖(WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℂ n)‖ ^ 2 := by
        simp [A, v, h_crd, mulVec, norm_sq_eq, ← mul_sum, mul_pow, dotProduct, fst_sum]
      _ ≤ N ^ 2 * (c * ‖v‖) ^ 2 := by
        grw [← hk_norm w]
        gcongr
        exact l2_opNorm_mulVec A v
      _ = N ^ 2 * c ^ 2 * ∑ j, ‖(W.vecAtPoint η j).1 w‖ ^ 2 := by
        rw [mul_pow, norm_sq_eq, mul_assoc]
  -- Square both sides and sum over the places.
  refine le_of_sq_le_sq ?_ (by positivity)
  simpa [mul_pow, norm_sq_eq, Fintype.sum_prod_type, ← mul_sum, archCoords] using
    sum_le_sum fun w (_ : w ∈ univ) ↦ h_place w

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

section ShortBasis

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.RealInnerProductSpace _root_.Prod

namespace New.Space

variable {E n : Type*} [Field E] [CMType E]
variable [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)
variable {N : ℕ} [NeZero N]

section

variable {E n : Type*} [Field E] [NumberField E] [Fintype n]

instance instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt : NeZero (differentIdeal ℤ (𝓞 E)).absNorm :=
  ⟨mt Ideal.absNorm_eq_zero_iff.mp differentIdeal_ne_bot⟩

end

end New.Space

end ShortBasis

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Local.ArtinMap
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.IsProGalois end GRHReadable.New.IsProGalois
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local and global Artin maps, algebraic Hecke characters and tame inertia

The file defines the local Artin map `New.artinAt` with values in `Γ^ab`, the global Artin map
`New.artinMap` of a number field `K`, and algebraic Hecke characters. In the parts on number fields,
`Γ` is the Galois group (`IsProGalois Γ K Ω`) of an algebraically closed field `Ω` over `K`; `Ω` has
no binder here (it is fixed elsewhere), and `New.ClosurePlace` is the type of valuation subrings of
`Ω`. For a local field, the file shows that the local Artin map sends uniformisers to inverse
Frobenii. At a place of a number field, it proves the main properties of the local Artin map
`New.localArtin`: the defining formula, compatibility with norms, its image, its relation to
`New.artinAt`, and tame inertia.

## Main definitions and results

* `New.artinAt`: the local Artin map at `v`, with values in the topological abelianisation of `Γ`.
* `New.artinMap`: the global Artin map from the finite ideles of `K` to the abelianised Galois
  group. It is chosen (`Classical.epsilon`) so that each character of `Γ` takes on it the product of
  its values on the local Artin maps. This file does not prove that such a map exists;
  `New.abelianLift_artinMap_eq_finprod_of_exists` gives the product formula when one does.
* `New.algHeckeChars`, `New.AlgHeckeChar`: algebraic Hecke characters, as characters of the finite
  ideles (`New.AlgHeckeChar.character`) together with their infinity type
  (`New.AlgHeckeChar.infinityType`).
* `New.IsPlaceOver.isLocalArtin_localArtin`: the formula holds; the local theory in `ℚ̄_p` then
  applies.
* `New.IsTameGenerator`, `New.IsPlaceOver.exists_eq_pow_and_apply_conj_eq_pow`: tame generators of
  inertia, and the values on inertia of a homomorphism of exponent prime to `w`.
* `New.IsPlaceOver.tameGenerator`, `New.IsPlaceOver.tame_inertia`,
  `New.IsPlaceOver.exists_isTameUnit`: a chosen tame generator, and a unit of `K_w`
  whose symbol it is and whose residue generates the units of the residue field.

Notions from other files:
* `New.localArtin Γ A w`: a chosen homomorphism from `K_w^×` to the topological abelianisation of
  the decomposition group of `A`, pinned down on `K^×` by `New.IsLocalArtin`.
* `New.IsCompletionEmb w p Γ A j`: embeddings of `K_w` and of `Ω` (by `j`) in `ℚ̄_p` that induce `A`
  and make the decomposition group of `A` the Galois group of `ℚ̄_p` over `K_w`.
* `New.IsLocalArtin`: The homomorphism `f : Lˣ → Γ^ab` satisfies `New.Cohomology.classOfInvariant (χ
  (f x)) = −(δχ ∪ x)` for all continuous characters `χ` and all `x` in `Lˣ`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring `A` of `Ω` lies over the prime `w` of `K`: an integer of
  `K` is in the maximal ideal of `A` exactly when it lies in `w`.
* `New.QZChar.abelianLift`: The homomorphism induced by the continuous character χ on the
  topological abelianisation of Γ, with values in ℚ/ℤ written multiplicatively.

## Relation to the literature

Known result: Local class field theory, with Brauer invariant, Artin map, norms and tame symbol. It
is proved for henselian fields such as fixed fields of decomposition groups, with the norm index in
prime degree coming from Tate's lemma on the Herbrand quotient. Source: J.-P. Serre, Local Fields
(1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Places.LocalFields`.
-/

noncomputable section

/-!
## The global Artin map and algebraic Hecke characters

* `New.star_locIdele`: complex conjugation of a CM field carries an idele with one component at `v`
  to the idele with the conjugate component at the conjugate place.
-/

/-!
## The local Artin map on uniformisers

One property of a homomorphism `F` with `New.IsLocalArtin Γ k A F`, the local Artin map of a local
field `k` with absolute Galois group `Γ` (`New.IsLocalGalois`).
-/

/-!
## The local Artin map at a place of a number field

Let `A` be a valuation subring of an algebraically closed `Ω` over the prime `w` of a number field
`K`, with decomposition group `D`. The map `New.localArtin` goes from `K_w^×` to `D^ab` and is
pinned down by `New.IsLocalArtin`: writing `Art` for `New.localArtin Γ A w`,
`χ (Art x) = -inv (χ, x)`, where `inv` is the local invariant (`New.Cohomology.classOfInvariant`
read backwards); so uniformisers go to inverse Frobenii.

`Γ` is the Galois group of `Ω / K`, and `(χ, x)` is the class `cyclicClass _ χ x` in `H²(D, Ω^×)`.
Valuations are multiplicative: `Valued.v x = exp (-n)` says that `x` has order `n` at `w`.
`New.FinPlace.q w`, written `w.q` or `q`, is the number of elements of the residue field.
-/

namespace New

open _root_.Filter _root_.WithZero _root_.Units _root_.Module _root_.LinearMap _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.DFunLike _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.IsProGalois _root_.Valued
open scoped _root_.Classical

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

/-! ### Continuity of homomorphisms on `K_w^×` -/

section

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} (h : IsPlaceOver A w)

namespace IsPlaceOver

include h
/-! ### The defining formula and norms -/

/-! ### The image of the local Artin map -/

/-- For a place `A` of `Ω` lying over the finite place `w` of the number field `K` (hypothesis `h`),
with `Γ` the Galois group of `Ω/K`, suppose `g⁻¹` is an arithmetic Frobenius at `A`, i.e.
`IsFrob A w.q g⁻¹` with `w.q` the size of the residue field. Then there is a uniformiser `x` of the
completion `K_w` (`v x = exp (-1)`) whose local Artin symbol `localArtin Γ A w x` equals
the image of `g` in the abelianised decomposition group of `A`. -/
lemma exists_localArtin_eq_of_isFrob {g : Γ} (hg : IsFrob A w.q g⁻¹) :
    ∃ x : (LocField w)ˣ, v x.val = exp (-1) ∧
      localArtin Γ A w x = (⟨g, inv_mem_iff.mp hg.left⟩ : decompGroup Γ A) :=
  h.exists_localArtin_eq_of_isFrob_pow (n := 1) (by rwa [pow_one])

/-! ### The map to the abelianised global group -/

open _root_.GRHReadable.Valuation _root_.Valuation

/-! ### The tame symbol, the tame generator and tame inertia -/

omit h in
/-- The tame formula for a local field `k`, whose Galois group `G` acts on `E` with valuation ring
`B`, and a local Artin map `F` for it (`New.IsLocalArtin`). Let `q` be the number of residues of
`k`. If the unit `u` of `k` has symbol `F u = g` and `y ^ (q - 1) = π` for a uniformiser `π` of `k`,
then `g • y / y` is congruent to `u` modulo the maximal ideal of `B`. -/
lemma valuation_smul_div_sub_lt_one {G k E : Type} [Group G] [TopologicalSpace G] [Field k]
    [Field E] [Algebra k E]
    [MulSemiringAction G E] {B : ValuationSubring E} [L : IsLocalGalois G k B]
    {F : kˣ →* TopologicalAbelianization G} (hF : IsLocalArtin G k B F) {π u : kˣ}
    (hπ : IsUniformiser B π.val) (hu : B.valuation (algebraMap k E u) = 1) {g : G} (hg : F u = g)
    {y : E} (hy : y ^ (residueCard k B - 1) = algebraMap k E π) :
    B.valuation (g • y / y - algebraMap k E u) < 1 := by
  -- Write the residue order as `n + 1`; then `n` is a unit of `B`.
  obtain ⟨n, hq⟩ : ∃ n : ℕ, residueCard k B = n + 1 :=
    Nat.exists_eq_add_one.mpr L.finite_residue.card_pos
  have hn_unit : B.valuation n = 1 := by
    simpa [hq] using map_one_sub_of_lt _ (valuation_residueCard_lt_one (k := k) (A := B))
  rw [hq, Nat.add_sub_cancel] at hy
  obtain ⟨hy_ne, hn⟩ := ne_zero_of_tame_root hn_unit hy
  obtain ⟨φ, hφ, hFπ⟩ : ∃ φ : G, IsFrob B (residueCard k B) φ ∧ F π = φ⁻¹ :=
    hF.exists_frob_of_isUniformiser hπ
  -- `k` contains the `n`-th roots of unity: `cyclotomicCharMod` is trivial on inertia and at `φ`,
  -- and the products `φ ^ m * i` with `i` in inertia are dense.
  have h_cyc : ∀ g : G, cyclotomicCharMod E n g = 1 := by
    obtain ⟨-, h_dense, -⟩ := L.frobenius_spec
    refine (h_dense hφ).eq ?_ (.of_isOpen_ker _ isOpen_ker_cyclotomicCharMod.out)
    simp [cyclotomicCharMod_eq_one_of_mem_inertiaGroup _ hn_unit, hφ.cyclotomicCharMod_eq hn_unit,
      hq, ← val_inj, ZMod.natCast_self]
  -- For `x` in `kˣ`, `a x` is an `n`-th root of `x` and `f x : G → ZMod n` its Kummer character.
  let ι (x : kˣ) : unitsRep.invariants := DiscreteUnits.ofBase G E (Additive.ofMul x)
  have h_kummer_exists (x : kˣ) :
      ∃ (a : (unitsModule G).V) (f : Z1 (Representation.trivial ℤ G (ZMod n))), n • a = ι x ∧
        ∀ b : (unitsModule G).V, n • b = ι x → ∀ g : G,
          (rootPowHom E n).val (f.val g) = unitsRep g b - b :=
    exists_kummer_cocycle h_cyc (ι x)
  choose a f ha hf using h_kummer_exists
  -- `c` is the cup product for the pairing `(i, j) ↦ μ (i * j)` into the `n`-th roots of unity;
  -- `c (f x) ξ` is minus the class `δξ ∪ x` that defines the Artin map.
  let μ : ZMod n →+ DiscreteUnits E := (rootPowHom E n).val
  let T : DiscreteModule ℤ G := .of (.trivial ℤ G (ZMod n))
  have equiv (g : G) (i j : T) : μ (T.ρ g i * T.ρ g j) = (unitsModule G).ρ g (μ (i * j)) := by
    simp [T, ← map_cyclotomicCharMod_mul, h_cyc]
  let c : ↥(Z1 T.ρ) →+ ↥(Z1 T.ρ) →+ (unitsModule G).H2 :=
    cupProduct (unitsModule G) T T (.compr₂ .mul μ) equiv
  have h_cup (x : kˣ) (ξ : ↥(Z1 T.ρ)) :
      c (f x) ξ = -cyclicClass unitsRep (ofZModCocycle n ξ) (ι x) :=
    mk_eq_neg_cyclicClass_ofZModCocycle (ha x) ξ _ fun g₁ g₂ ↦ by
      simp [μ, T, ← hf x (a x) (ha x), ← map_nsmul, mul_comm]
  -- The cup product is anticommutative. Through `h_cup` and the definition of the Artin map this
  -- says that `f π` at `g` equals `f u` at `φ`.
  have h_anti : c (f u) (f π) = -c (f π) (f u) := by
    rw [← cupProduct_flip (W := unitsModule G) (M := T) (N := T) (.compr₂ .mul μ) equiv]
    -- The flipped pairing `(i, j) ↦ μ (j * i)` is the pairing itself, as `ZMod n` is commutative.
    have h_flip : (AddMonoidHom.compr₂ .mul μ : T →+ T →+ DiscreteUnits E).flip =
        .compr₂ .mul μ := by
      ext i j
      simp [mul_comm]
    simp only [c, h_flip]
  have h_symbol : (f π).val g = (f u).val φ := by
    -- By `h_cup` and the defining formula `hF` at `F u = g` and `F π = φ⁻¹`, `h_anti` says that two
    -- invariants agree; `classOfInvariant` and `QZ.ofZMod` are injective.
    have h_inv :
        classOfInvariant G k B (abelianLift (ofZModCocycle n (f π)) g).toAdd =
          -classOfInvariant G k B (abelianLift (ofZModCocycle n (f u)) (φ⁻¹ : G)).toAdd := by
      rw [← hg, ← hFπ, hF, hF, ← h_cup, ← h_cup, h_anti]
    obtain ⟨h_inj, -⟩ := L.isClassOfInvariant_classOfInvariant
    simpa [h_inj.eq_iff, QZ.ofZMod_injective.eq_iff] using h_inv
  -- In terms of the root `r = a u` of `u` in `E` this is `g • y / y = φ • r / r`.
  let r : E := (Additive.toMul (α := Eˣ) (a u)).val
  have hr_pow : r ^ n = algebraMap k E u := by simpa [ι, DiscreteUnits.ext_iff] using ha u
  have hr_unit : B.valuation r = 1 := by simpa [← hr_pow, hn.out] using hu
  have h_kummer : g • y / y = φ • r / r := by
    let Y : DiscreteUnits E := Additive.ofMul (mk0 y hy_ne)
    have h_Y : (rootPowHom E n).val ((f π).val g) = unitsRep g Y - Y := hf π Y (ext hy) g
    simpa [Y, r, DiscreteUnits.ext_iff, h_symbol, hf u (a u) (ha u)] using h_Y.symm
  -- `φ • r / r` is congruent to `r ^ n = u`, as `φ` is a Frobenius and `r` is a unit.
  have h_frob : B.valuation (φ • r - r ^ (n + 1)) < 1 := by simpa [hq] using hφ.right r hr_unit.le
  have h_eq : φ • r / r - algebraMap k E u = (φ • r - r ^ (n + 1)) / r := by
    rw [← hr_pow, sub_div, pow_succ, mul_div_cancel_right₀ _ (Units.ne_zero _)]
  rw [h_kummer, h_eq, map_div₀, hr_unit, div_one]
  exact h_frob

/-- Let `A` lie over `w`, let `π` in `K` be a uniformiser for `A` and `y ^ (w.q - 1) = π`, where
`w.q` is the number of residues of `w`, and let `u` be a unit of `K_w` (`v u = 1`, with `v` the
valuation of `K_w`) with local Artin symbol `s`. Then for `x` in `K`, `u` is congruent to `x` modulo
the maximal ideal of `K_w` if and only if `s • y / y` is congruent to `x` modulo the maximal ideal
of `A`.

A variant of the tame symbol congruence of local reciprocity. Residue classes are compared only
through elements of `K`. -/
lemma valuation_sub_lt_one_iff_of_localArtin_eq {π : K} (hπ : IsUniformiser A π)
    {s : decompGroup Γ A}
    {u : (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w)ˣ} (hu : v u.val = 1)
    (hs : localArtin Γ A w u = s) {y : Ω} (hy : y ^ (w.q - 1) = algebraMap K Ω π) {x : K} :
    v (u.val - algebraMap K (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w) x) < 1 ↔
      A.valuation (s.val • y / y - algebraMap K Ω x) < 1 := by
  have π_val : v (algebraMap K (LocField w) π) = exp (-1) := by
    rw [v_algebraMap_eq_valuation, h.isUniformiser_iff.mp hπ]
  obtain ⟨p, hp_prime, alg, j, ⟨emb⟩⟩ := h.exists_isCompletionEmb Γ
  obtain rfl : (intQpBar p).comap j = A := emb.comap_eq
  let ι : LocField w →+* PadicAlgCl p := algebraMap (LocField w) (PadicAlgCl p)
  -- The valuations of `K_w` and of `ℚ̄_p` restricted to `K_w` have the same valuation ring.
  have equiv : ((intQpBar p).valuation.comap ι).IsEquiv (Valued.v : Valuation (LocField w) _) :=
    (isEquiv_iff_valuationSubring ..).mpr emb.valRingBelow_eq
  have π_ne : algebraMap K (LocField w) π ≠ 0 := ne_zero_of_map (π_val.trans_ne exp_ne_zero)
  have hy_j : j y ^ (residueCard (LocField w) (intQpBar p) - 1) =
      ι (algebraMap K (LocField w) π) := by
    rw [emb.residueCard_eq, ← map_pow, hy, emb.map_algebraMap]
  -- The tame formula in `ℚ̄_p`: `s • j y / j y ≡ u` modulo the maximal ideal of `intQpBar p`.
  have tame : (intQpBar p).valuation (s • j y / j y - ι u) < 1 :=
    valuation_smul_div_sub_lt_one (L := emb.toIsLocalGalois) (h.isLocalArtin_localArtin emb).left
      (π := mk0 _ π_ne)
      (emb.isUniformiser_iff.mpr π_val) (equiv.eq_one_iff_eq_one.mpr hu) hs hy_j
  -- So `u ≡ x` if and only if `s • j y / j y ≡ x`, which `j` carries back to `Ω`.
  calc _ ↔ (intQpBar p).valuation (ι (u - algebraMap K _ x)) < 1 := equiv.lt_one_iff_lt_one.symm
    _ ↔ (intQpBar p).valuation (s • j y / j y - ι u + ι (u - algebraMap K _ x)) < 1 :=
      (((intQpBar p).valuation.ltAddSubgroup 1).add_mem_cancel_left tame).symm
    _ ↔ ((intQpBar p).comap j).valuation (s.val • y / y - algebraMap K Ω x) < 1 := by
      simp [ι, ← emb.equivariant, emb.map_algebraMap, Subgroup.smul_def, comap_apply_lt_one_iff]

end IsPlaceOver

end

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ArtinMap
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable {U}

/-- The local symbol of an unramified character. Let `A` be a place of `Ω` over `v`, let `χ` be
trivial on the inertia group of `A`, and let `φ` be a Frobenius element at `A`. Then `χ` takes the
local symbol at `v` of `x ∈ Kˣ` to `(v.valuation K x).log • χ φ`, that is `-(ord_v x • χ φ)` where
`ord_v x = -(v.valuation K x).log`.
This is a form of the local reciprocity map in the unramified case (Serre, Local Fields).
Uniformisers go to geometric Frobenius, hence the minus sign. -/
lemma abelianLift_artinAt_of_inertiaGroup_le_ker (h_unr : inertiaGroup Γ A ≤ ker χ) {φ : Γ}
    (hφ : IsFrob A v.q φ) (x : Kˣ) :
    abelianLift χ (New.artinAt Γ v (ideleAt v (principalIdele x))) =
      Multiplicative.ofAdd ((v.valuation K x).log • χ.val φ) := by
  -- A uniformiser `π` of the completion whose local symbol is the class of `φ⁻¹`.
  obtain ⟨π, hπ_val, hπ_art⟩ := h.exists_localArtin_eq_of_isFrob (by rwa [inv_inv] :
    IsFrob A v.q φ⁻¹⁻¹)
  have h_art_π : New.artinAt Γ v π = ((φ⁻¹ : Γ) : TopologicalAbelianization Γ) :=
    h.artinAt_eq_of_localArtin_eq hπ_art
  -- Multiplying `x` by the power of `π` that cancels its valuation gives a unit, and an
  -- unramified `χ` kills the symbol of a unit.
  let u : (LocField v)ˣ := ideleAt v (principalIdele x) * π ^ (v.valuation K x).log
  have hu : Valued.v u.val = 1 := by
    have h_cancel : v.valuation K x * WithZero.exp (-(v.valuation K x).log) = 1 := by
      rw [WithZero.exp_neg, WithZero.exp_log (by simp), mul_inv_cancel₀ (by simp)]
    simpa [u, ideleAt, hπ_val] using h_cancel
  have h_unit_symbol : abelianLift χ (New.artinAt Γ v u) = 1 :=
    (h.artinAt_units_trivial_iff_inertiaGroup_le χ).mpr h_unr u hu
  simpa [u, h_art_π, mul_inv_eq_one] using h_unit_symbol

end IsPlaceOver

/-! ### The global Artin map -/

/- `χ` is a character of `Γ` and `L` a number field over `K`. -/
variable (χ : QZChar Γ) {L : Type} [Field L] [EmbeddedNumberField L] [Algebra K L]
  [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

attribute [local simp] _root_.GRHReadable.New.abelianLift_artinMap_eq_finprod
/-- Norm compatibility of the Artin map. Let `L / K` be an extension of number fields embedded in
`Ω`, let `Γ` and `Γ'` be their absolute Galois groups (topological groups acting on `Ω`), let `j` be
an endomorphism of `Ω` that extends `K → L`, and let `j` carry the action of `g ∈ Γ` to that of
`g' ∈ Γ'`. If the Artin symbol of the finite idele `y` of `L` is the class of `g'`, then the Artin
symbol of the norm of `y` to `K` is the class of `g`. -/
lemma artinMap_map_adeleNorm {Γ' : Type} [Group Γ'] [TopologicalSpace Γ'] [MulSemiringAction Γ' Ω]
    [IsProGalois Γ' L Ω] {y : (𝔸f L)ˣ} {g : Γ} {g' : Γ'} (hy : artinMap Γ' y = g') (j : Ω →+* Ω)
    (hj : ∀ x : K, j (algebraMap K Ω x) = algebraMap L Ω (algebraMap K L x))
    (hg : ∀ z : Ω, j (g • z) = g' • j z) :
    artinMap Γ (y.map (adeleNorm K L)) = g := by
  -- Both `a ↦ χ (Art (N a))` and `a ↦ χ (φ (Art a))` are continuous homomorphisms, where `φ` is
  -- the restriction along `j`; they agree on ideles with one component, hence everywhere
  -- (`mem_of_locIdele_mem`).
  obtain ⟨φ, hφ⟩ : ∃ φ : Γ' →ₜ* Γ, ∀ (s : Γ') (z : Ω), j (φ s • z) = s • j z :=
    exists_galois_restrict Γ Γ' j fun s x ↦ by rw [hj, smul_algebraMap]
  -- `φ g'` and `g` act in the same way on `Ω`.
  obtain rfl : φ g' = g := G.faithful.1 fun z ↦ j.injective ((hφ g' z).trans (hg z).symm)
  refine abelianization_ext fun χ ↦ ?_
  let H : Subgroup (𝔸f L)ˣ :=
    ((abelianLift χ).comp ((artinMap Γ).comp (Units.map (adeleNorm K L)))).eqLocus
      ((abelianLift (comap φ χ)).comp (artinMap Γ'))
  -- Both homomorphisms are continuous.
  have H_closed : IsClosed H.carrier := by
    refine isClosed_eq ?_ ?_ <;> simp only [MonoidHom.coe_comp] <;> fun_prop
  have loc_mem (w : FinPlace L) (x : (LocField w)ˣ) : locIdele w x ∈ H := by
    have hw : IsPlaceOver (placeOver w) w := w.isPlaceOver_placeOver
    obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective (localArtin Γ' (placeOver w) w x)
    have hv : IsPlaceOver ((placeOver w).comap j) (w.below K) := by
      simp [IsPlaceOver, hj, comap_apply_lt_one_iff, ← hw _]
    -- Local norm compatibility: the norm of `x` has symbol `φ s` if `x` has symbol `s`.
    have h_norm : artinMap Γ ((locIdele w x).map (adeleNorm K L)) = φ s := by
      rw [adeleNorm_locIdele, artinMap_locIdele]
      exact hv.artinAt_eq_of_localArtin_eq
        ((hw.isNormCompatible φ.toMonoidHom j hφ hj).localArtin_localNorm hs.symm)
    -- So both homomorphisms take the value `χ (φ s)`.
    refine (congrArg (abelianLift χ) h_norm).trans ?_
    simp [hw.artinAt_eq_of_localArtin_eq hs.symm, abelianLift_mk, QZChar.comap]
  have hy_mem : y ∈ H := mem_of_locIdele_mem H_closed fun w ↦ loc_mem w (ideleAt w y)
  calc abelianLift χ (artinMap Γ (y.map (adeleNorm K L)))
      = abelianLift (comap φ χ) (artinMap Γ' y) := hy_mem
    _ = abelianLift χ (φ g') := congrArg (abelianLift (comap φ χ)) hy

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.IdelicThetaSum
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Continuous end GRHReadable.Continuous
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Idelic theta sums over principal ideles as Riemann sums

This file proves the lattice-sum estimate behind the continuation of Hecke `L`-functions to
`s = 1`. Ideles are pairs of a unit of the Minkowski space `mixedSpace K` and a finite idele. The
file defines the principal ideles, the module of an idele, an adelic tent and its theta sum over
the principal ideles. It writes theta sums as Riemann sums over the image of `K`. It shows that
`thetaSum d (r / 3) b` depends, up to an error, only on the module of `b`.

## Main definitions and results

* `New.ZetaIntegral.principalIdeles`: the image of `Kˣ` in the idele group;
  `New.ZetaIntegral.ideleModule` is the module of an idele.
* `New.ZetaIntegral.adelicTent r d`: a tent of height and radius `r` at `1` times the indicator of
  `d * (x - 1) ∈ Ô`.
* `New.ZetaIntegral.thetaSum d r b`: the sum of the tent over the coset of `b` modulo the
  principal ideles. `New.ZetaIntegral.exists_abs_sub_thetaSum_le_mul_rpow`: `thetaSum d (r / 3) b`
  depends only on the module `l` of `b`, up to an error: for each `l > 0` some `i` has
  `|i - thetaSum d (r / 3) b| ≤ C * l ^ δ * thetaSum d r b` for all `b` of module `l`.

Notions from other files:
* `New.finIdeleAbs`: The module |x| of a finite idele x: the adelic absolute value of the idele with
  finite part x and component 1 at infinity.
* `New.Ô`: The subring Ô of finite adeles of K that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne` for sources.
-/

noncomputable section

section IdelicThetaSum

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Metric _root_.NumberField.mixedEmbedding _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.ENNReal _root_.Module _root_.Algebra _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup _root_.ContinuousLinearMap _root_.MeasureTheory.Measure.ContinuousLinearMap _root_.Units _root_.NumberField.Units _root_.GRHReadable.Continuous _root_.Continuous _root_.Real

namespace New.ZetaIntegral

/-! ### The principal ideles, the module and the test function -/

variable {K : Type*} [Field K] [NumberField K]
  (r : ℝ) (d : (𝔸f K)ˣ) (a : (mixedSpace K)ˣ × (𝔸f K)ˣ)

/-! ### Continuity, scaling and supports -/

/-! ### Theta sums as Riemann sums over the image of `K` -/

open scoped _root_.Classical in
open scoped _root_.Pointwise in
/-- One cell of the Riemann sum. Let `F ⊆ closedBall 0 R ×ˢ Ô K` be measurable of volume one, let
`c` be an idele with infinite part of norm less than `t * r / 3` and `d` times its finite part
integral, and let `y` be in the image of `K`. Then the mean over `y + F` of the tent of radius
`(r - R * t * r) / 3` at `c * x` is within `R * t` times the tent of radius `r` at `c * y` of
the tent of radius `r / 3` at `c * y`. -/
lemma norm_setIntegral_vadd_sub_adelicTent_le {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (hr : 0 < r)
    {F : Set (mixedSpace K × 𝔸f K)}
    (hF_sub : F ⊆ closedBall (0 : mixedSpace K) R ×ˢ (Ô K : Set (𝔸f K)))
    (hF_meas : MeasurableSet F) (hF_vol : volume F = 1) {c : (mixedSpace K)ˣ × (𝔸f K)ˣ}
    (hc_inf : ‖(c.map val val).fst‖ < t * r / 3) (hc_fin : d.val * (c.map val val).snd ∈ Ô K)
    (y : ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range) :
    ‖(∫ x in y +ᵥ F, adelicTent ((r - R * t * r) / 3) d (c.map val val * x)) -
        adelicTent (r / 3) d (c.map val val * y)‖ ≤
      R * t * adelicTent r d (c.map val val * y) := by
  -- The mean of a function over a cell lies in a closed ball if the function does at each point.
  have : IsAddHaarMeasure (volume : Measure (mixedSpace K × 𝔸f K)) := prod.instIsAddHaarMeasure ..
  have : IsProbabilityMeasure (volume.restrict (y +ᵥ F)) :=
    ⟨by rw [Measure.restrict_apply_univ, AddSubgroup.vadd_def, measure_vadd, hF_vol]⟩
  have h_int : Integrable fun x ↦ adelicTent ((r - R * t * r) / 3) d (c.map val val * x) :=
    (hasCompactSupport_adelicTent_mul ((r - R * t * r) / 3) d c).integrable
  rw [← mem_closedBall_iff_norm]
  refine (convex_closedBall _ _).integral_mem isClosed_closedBall
    (ae_restrict_of_forall_mem (hF_meas.const_vadd y) ?_) h_int.restrict
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz_ball, hz_int⟩ : z.fst ∈ closedBall (0 : mixedSpace K) R ∧ z.snd ∈ Ô K := hF_sub hz
  have h_inf : ‖(c.map val val * z).fst‖ ≤ R * t * r / 3 :=
    (norm_mul_le_of_le hc_inf.le (mem_closedBall_zero_iff.mp hz_ball)).trans_eq (by ring)
  have h_fin : d.val * (c.map val val * z).snd ∈ Ô K := by
    simpa [mul_assoc] using mul_mem hc_fin hz_int
  change |adelicTent ((r - R * t * r) / 3) d (c.map val val * ((y : mixedSpace K × 𝔸f K) + z)) -
      adelicTent (r / 3) d (c.map val val * y)| ≤ R * t * adelicTent r d (c.map val val * y)
  rw [mul_add]
  exact abs_adelicTent_add_sub_le r d hr (mul_pos hR ht) _ (c.map val val * z) h_inf h_fin

open scoped _root_.Pointwise in
/-- Let `0 < r < 1`, and for an idele `b` let `thetaSum d ρ b` be the sum of the adelic tent
`adelicTent ρ d` of radius `ρ` (built from the finite idele `d`) over the coset of `b` modulo the
principal ideles `Kˣ`. There are `δ > 0` and `C > 0` such that for every `l > 0` some number `i` is
within `C * l ^ δ * thetaSum d r b` of `thetaSum d (r / 3) b`, for all ideles `b` of module `l`. The
bound on `r` makes the tents of radius `r` and `r / 3` vanish at `0`, so the theta sums may be taken
over all of `K`. -/
lemma exists_abs_sub_thetaSum_le_mul_rpow (hr_pos : 0 < r) (hr : r < 1) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ l > (0 : ℝ), ∃ i : ℝ, ∀ b : (mixedSpace K)ˣ × (𝔸f K)ˣ,
      ideleModule b = l → |i - thetaSum d (r / 3) b| ≤ C * l ^ δ * thetaSum d r b := by
  classical
  -- Take a fundamental domain `F` of volume one for `K` in its adeles. Blichfeldt's lemma moves `b`
  -- by a principal idele `γ` to a small `b * γ`; then `thetaSum d (r / 3) b` is a Riemann sum, over
  -- the cells `y +ᵥ F`, for an integral of `adelicTent` that depends only on `ideleModule b`.
  let j : K →+ mixedSpace K × 𝔸f K := ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom
  have : IsAddHaarMeasure (volume : Measure (mixedSpace K × 𝔸f K)) := prod.instIsAddHaarMeasure ..
  have : Countable j.range := (countable_range j).to_subtype
  obtain ⟨R, hR, h_fund⟩ :
      ∃ R > (0 : ℝ), HasFundDomain j (closedBall (0 : mixedSpace K) R ×ˢ (Ô K : Set (𝔸f K))) :=
    exists_hasFundDomain (mixedEmbedding K) (.refl ℝ (mixedSpace K)) (.id volume) fun _ ↦ rfl
  have h_disc : DiscreteTopology j.range := h_fund.isCovolOneLattice.toDiscreteTopology
  obtain ⟨-, F, hF_sub, hF_meas, hF_vol, hF_uniq⟩ := h_fund
  -- A unique `y ∈ K` with `j y + x ∈ F` is a unique element of `j.range`, as `j` is injective.
  have hF : IsAddFundamentalDomain j.range F := .mk' hF_meas.nullMeasurableSet fun x ↦
    (j.ofInjective (RingHom.injective _)).existsUnique_congr_right.mp (hF_uniq x)
  -- `n` copies of the box of radius `r / 6` have volume above `1 = volume F`.
  have h_box_ne_zero : volume (adelicBox d (r / 6)) ≠ 0 :=
    (isOpen_adelicBox d _).measure_ne_zero volume ⟨0, by simpa [adelicBox] using hr_pos⟩
  obtain ⟨n, hn, hn_vol⟩ : ∃ n : ℕ, 0 < n ∧ 1 < (n : ℝ≥0∞) * volume (adelicBox d (r / 6)) :=
    exists_nat_pos_mul_gt h_box_ne_zero one_ne_top
  refine ⟨(finrank ℚ K : ℝ)⁻¹, by simp [finrank_pos], R * (n : ℝ) ^ (finrank ℚ K : ℝ)⁻¹,
    by positivity, fun l hl ↦ ?_⟩
  let t : ℝ := ((n : ℝ) * l) ^ (finrank ℚ K : ℝ)⁻¹
  have ht : 0 < t := by positivity
  refine ⟨integral (ENNReal.ofReal l⁻¹ • volume) (adelicTent ((r - R * t * r) / 3) d),
    fun b hb ↦ ?_⟩
  -- Blichfeldt: as `t ^ [K : ℚ] = n * l`, the preimage of the box of radius `t * (r / 6)` under
  -- multiplication by `b` has `n` times the volume of the box of radius `r / 6`, which is more
  -- than the volume of `F`.
  have h_scale : (ideleModule b)⁻¹ * t ^ finrank ℚ K = n := by
    rw [hb, Real.rpow_inv_natCast_pow (by positivity) finrank_pos.ne']
    field_simp
  have h_vol : volume F < volume ((b.map val val * ·) ⁻¹' adelicBox d (t * (r / 6))) := by
    rwa [hF_vol, volume_preimage_idele_mul_adelicBox d ht b, h_scale, ENNReal.ofReal_natCast]
  obtain ⟨γ, hγ_inf, hγ_fin⟩ : ∃ γ : principalIdeles K,
      ‖((b * γ.val).map val val).fst‖ < 2 * (t * (r / 6)) ∧
        d.val * ((b * γ.val).map val val).snd ∈ Ô K :=
    exists_principal_mul_mem_box d b hF h_vol
  have hγ_small : ‖((b * γ.val).map val val).fst‖ < t * r / 3 := by linarith
  -- `f ρ` is the tent of radius `ρ` after multiplication by `b * γ`. For `ρ ≤ 1` the term of `0`
  -- vanishes, so `thetaSum d ρ b` is the sum of `f ρ` over `j.range`; and the integral of `f ρ` is
  -- the sum of its integrals over the cells.
  let f : ℝ → mixedSpace K × 𝔸f K → ℝ := fun ρ x ↦ adelicTent ρ d ((b * γ.val).map val val * x)
  have h_sum (ρ : ℝ) (hρ : ρ ≤ 1) : HasSum (fun y : j.range ↦ f ρ y) (thetaSum d ρ b) :=
    hasSum_adelicTent_mul_range d h_disc hρ b γ
  have h_cells (ρ : ℝ) : HasSum (fun y : j.range ↦ ∫ x in y +ᵥ F, f ρ x) (∫ x, f ρ x) := by
    have h_int : Integrable (f ρ) := (hasCompactSupport_adelicTent_mul ρ d (b * γ.val)).integrable
    rw [← hF.sum_restrict] at h_int
    simpa only [hF.sum_restrict] using hasSum_integral_measure h_int
  -- Each cell is within `R * t` times the tent of radius `r` of its term of `thetaSum d (r / 3) b`.
  have h_bound :
      ‖(∫ x, f ((r - R * t * r) / 3) x) - thetaSum d (r / 3) b‖ ≤ R * t * thetaSum d r b :=
    ((h_cells _).sub (h_sum (r / 3) (by linarith))).norm_le_of_bounded
      ((h_sum r hr.le).mul_left (R * t)) <|
      norm_setIntegral_vadd_sub_adelicTent_le r d hR ht hr_pos hF_sub hF_meas hF_vol hγ_small hγ_fin
  -- Change variables by `b * γ`, of module `l`.
  have h_module : ideleModule (b * γ.val) = l := by
    rw [map_mul, ideleModule_principal_eq_one, mul_one, hb]
  have h_change : ∫ x, adelicTent ((r - R * t * r) / 3) d x ∂(ENNReal.ofReal l⁻¹ • volume) =
      ∫ x, f ((r - R * t * r) / 3) x := by
    rw [← h_module]
    exact ((measurePreserving_idele_mul (b * γ.val)).hasLaw.integral_comp (by fun_prop)).symm
  rw [h_change]
  calc |(∫ x, f ((r - R * t * r) / 3) x) - thetaSum d (r / 3) b|
      ≤ R * t * thetaSum d r b := h_bound
    _ = R * (n : ℝ) ^ (finrank ℚ K : ℝ)⁻¹ * l ^ (finrank ℚ K : ℝ)⁻¹ * thetaSum d r b := by
        rw [mul_assoc R ((n : ℝ) ^ (finrank ℚ K : ℝ)⁻¹), ← Real.mul_rpow n.cast_nonneg hl.le]

open scoped _root_.Pointwise in
/-- Let `0 < r < 1`, and let `Θ r b` be the theta sum `thetaSum d r b`. (a) The principal ideles
are discrete. (b) The estimate of `exists_abs_sub_thetaSum_le_mul_rpow`, with `|Θ r b|` in the
bound. -/
lemma exists_abs_sub_thetaSum_le (hr_pos : 0 < r) (hr : r < 1) :
    let Θ (r : ℝ) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) :=
      ∑' γ : principalIdeles K, adelicTent r d ((γ.val * b).map val val)
    DiscreteTopology (principalIdeles K) ∧
    ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ l > (0 : ℝ), ∃ i : ℝ, ∀ b : (mixedSpace K)ˣ × (𝔸f K)ˣ,
      ideleModule b = l → |i - Θ (r / 3) b| ≤ C * l ^ δ * |Θ r b| := by
  classical
  intro Θ
  have : IsAddHaarMeasure (volume : Measure (mixedSpace K × 𝔸f K)) := prod.instIsAddHaarMeasure ..
  obtain ⟨R, -, h_fund⟩ :=
    exists_hasFundDomain (mixedEmbedding K) (.refl ℝ (mixedSpace K)) (.id volume) fun _ ↦ rfl
  obtain ⟨δ, hδ, C, hC, h_approx⟩ := exists_abs_sub_thetaSum_le_mul_rpow r d hr_pos hr
  refine ⟨discreteTopology_principalIdeles h_fund.isCovolOneLattice.toDiscreteTopology, δ, hδ, C,
    fun l hl ↦ ?_⟩
  obtain ⟨i, hi⟩ := h_approx l hl
  exact ⟨i, fun b hb ↦ (hi b hb).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))⟩

end New.ZetaIntegral

end IdelicThetaSum

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.ContinuationAtOne
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.ZetaIntegral end GRHReadable.New.ZetaIntegral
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

omit [PlaceEmbedding K] in
open _root_.Units _root_.NumberField.Units _root_.GRHReadable.New.ZetaIntegral in
/-- Unfolding. Let `X` be a character of the ideles `a = (t, x)` (`t` at infinity, `x` at the
finite places) that is trivial on the principal ideles, and suppose that `X a` times the tent
`adelicTent ρ d a` times `|a| ^ s` is `A t * B x`, with `A` and `B` integrable. Here
`|a| = ideleModule a` is the module of `a`. Translate by an idele `g` of module one.
Then `X g * X a` times the theta sum `∑' γ, adelicTent ρ d (γ * g * a)` over the principal ideles
`γ` times `|a| ^ s` is integrable on the idele classes (the quotient of the Haar measure), with
integral `(∫ A) * ∫ B`. -/
lemma integral_tsum_adelicTent_eq_mul [DiscreteTopology (principalIdeles K)]
    {X : (mixedSpace K)ˣ × (𝔸f K)ˣ →* ℂ} (hX_principal : ∀ γ : principalIdeles K, X γ = 1)
    {ρ s : ℝ} {d : (𝔸f K)ˣ} {A : (mixedSpace K)ˣ → ℂ} {B : (𝔸f K)ˣ → ℂ}
    (hA : Integrable A .haar) (hB : Integrable B .haar)
    (h_split : ∀ a : (mixedSpace K)ˣ × (𝔸f K)ˣ,
      A a.fst * B a.snd = X a * adelicTent ρ d (a.map val val) * (ideleModule a ^ s : ℝ))
    {g : (mixedSpace K)ˣ × (𝔸f K)ˣ} (hg : ideleModule g = 1) :
    Integrable (fun a : (mixedSpace K)ˣ × (𝔸f K)ˣ ↦ X g * X a *
        (∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * (g * a)).map val val) : ℝ) *
        (ideleModule a ^ s : ℝ)) ((principalIdeles K).quotMeasure (Measure.haar.prod .haar)) ∧
      ∫ a : (mixedSpace K)ˣ × (𝔸f K)ˣ, X g * X a *
        (∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * (g * a)).map val val) : ℝ) *
        (ideleModule a ^ s : ℝ) ∂(principalIdeles K).quotMeasure (Measure.haar.prod .haar) =
      (∫ t : (mixedSpace K)ˣ, A t ∂.haar) * ∫ x : (𝔸f K)ˣ, B x ∂.haar := by
  -- Apply Weil's formula for the principal ideles to `a ↦ A t * B x` at `g * a`.
  obtain ⟨h_weil_int, h_weil_eq⟩ :=
    integral_quotMeasure_tsum (principalIdeles K) ((hA.mul_prod hB).comp_mul_left g)
  -- As `X γ = 1` and `|γ| = 1` for principal `γ` and `|g| = 1`, the integrand is the sum of
  -- `A t * B x` over the translates `g * γ * a`.
  have h_integrand (a : (mixedSpace K)ˣ × (𝔸f K)ˣ) : X g * X a *
      (∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * (g * a)).map val val) : ℝ) *
      (ideleModule a ^ s : ℝ) =
      ∑' γ : principalIdeles K, A (g * (γ.val * a)).fst * B (g * (γ.val * a)).snd := by
    simp only [h_split, mul_left_comm g, map_mul X, map_mul ideleModule, hX_principal, hg,
      ideleModule_principal_eq_one, one_mul, tsum_mul_left, tsum_mul_right, ← ofReal_tsum]
  simp only [h_integrand]
  refine ⟨h_weil_int, h_weil_eq.trans ?_⟩
  rw [integral_mul_left_eq_self (fun a ↦ A a.fst * B a.snd) g, integral_prod_mul]

open scoped _root_.Classical in
omit [PlaceEmbedding K] in
open _root_.Units _root_.NumberField.Units _root_.Real _root_.GRHReadable.New.ZetaIntegral in
/-- Unfolding for the tent of radius `ρ` at infinity and the level tent at the finite places. Let
`X` be trivial on the principal ideles with `X (t, x) = X (t, 1) * ψ x`, `g` of module one, and the
integrands at infinity and at the finite places integrable. Then `X g * X a` times the theta sum
`∑' γ, adelicTent ρ d (γ * g * a)` times `|a| ^ s` is integrable on the idele classes, and its
integral is the integral at infinity times the integral `I` at the finite places. -/
lemma integral_tsum_adelicTent_eq_integral_mul [DiscreteTopology (principalIdeles K)]
    {X : (mixedSpace K)ˣ × (𝔸f K)ˣ →* ℂ} (hX_principal : ∀ γ : principalIdeles K, X γ = 1)
    (hX_split : ∀ (t : (mixedSpace K)ˣ) (x : (𝔸f K)ˣ), X (t, x) = X (t, 1) * ψ x)
    {ρ s : ℝ} {d : (𝔸f K)ˣ} {I : ℂ}
    (hA : Integrable (fun t : (mixedSpace K)ˣ ↦
      max (ρ - dist t.val 1) 0 * X (t, 1) * (ideleModule (t, 1) ^ s : ℝ)) .haar)
    (hB : Integrable (fun x : (𝔸f K)ˣ ↦
      (adelicTent 1 d (1, x.val) : ℂ) * ψ x * (finIdeleAbs x ^ s : ℝ)) .haar)
    (hB_eq : ∫ x : (𝔸f K)ˣ, (adelicTent 1 d (1, x.val) : ℂ) * ψ x * (finIdeleAbs x ^ s : ℝ)
      ∂.haar = I)
    {g : (mixedSpace K)ˣ × (𝔸f K)ˣ} (hg : ideleModule g = 1) :
    Integrable (fun a : (mixedSpace K)ˣ × (𝔸f K)ˣ ↦ X g * X a *
        (∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * (g * a)).map val val) : ℝ) *
        (ideleModule a ^ s : ℝ)) ((principalIdeles K).quotMeasure (Measure.haar.prod .haar)) ∧
      ∫ a : (mixedSpace K)ˣ × (𝔸f K)ˣ, X g * X a *
        (∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * (g * a)).map val val) : ℝ) *
        (ideleModule a ^ s : ℝ) ∂(principalIdeles K).quotMeasure (Measure.haar.prod .haar) =
      (∫ t : (mixedSpace K)ˣ,
        max (ρ - dist t.val 1) 0 * X (t, 1) * (ideleModule (t, 1) ^ s : ℝ) ∂.haar) * I := by
  -- The integrand factors as the integrand at infinity times the integrand at the finite places.
  have h_split (a : (mixedSpace K)ˣ × (𝔸f K)ˣ) :
      max (ρ - dist a.fst.val 1) 0 * X (a.fst, 1) * (ideleModule (a.fst, 1) ^ s : ℝ) *
        ((adelicTent 1 d (1, a.snd.val) : ℂ) * ψ a.snd * (finIdeleAbs a.snd ^ s : ℝ)) =
      X a * adelicTent ρ d (a.map val val) * (ideleModule a ^ s : ℝ) := by
    by_cases ha : d * (a.snd.val - 1) ∈ Ô K
    · -- Split the module of `a` into its two factors; the sides then differ only in the order.
      simp [ha, hX_split a.fst a.snd, ideleModule, mul_rpow, finIdeleAbs]
      ring
    · simp [ha]
  rw [← hB_eq]
  exact integral_tsum_adelicTent_eq_mul hX_principal hA hB h_split hg

open _root_.Units _root_.NumberField.Units _root_.Real _root_.GRHReadable.New.ZetaIntegral in
/-- Let `ψ ≠ 1` be the finite part of a Hecke character of type `n` (`IsHeckeOfType ψ n`). There
are a finite set `T` of finite places and functions `F G : ℝ → ℂ`, both analytic at `1`, with
`G 1 ≠ 0` and `F s = G s * eulerProd (heckeCoeff ψ T) s` for real `s > 1`, where
`eulerProd (heckeCoeff ψ T)` is the Euler product of `ψ` over the places outside `T`. -/
lemma exists_analyticAt_one_mul_eulerProd (h : IsHeckeOfType ψ n) (hψ_ne : ψ ≠ 1) :
    ∃ (T : Finset (FinPlace K)) (F G : ℝ → ℂ), AnalyticAt ℝ F 1 ∧ AnalyticAt ℝ G 1 ∧ G 1 ≠ 0 ∧
      ∀ s : ℝ, 1 < s → F s = G s * eulerProd (heckeCoeff ψ T) s := by
  classical
  -- Unfold the zeta integral over the idele classes into an integral of a theta sum. The
  -- difference of two translates converges a little to the left of `1`, so is analytic at `1`.
  -- We translate by an idele `c` of module one with `X c ≠ 1`, for `X` the idele character.
  obtain ⟨X, hX_principal, hX_split, hX_cont, c, hc_mod, hc⟩ := h.exists_idele_character hψ_ne
  -- The integrand `A` at infinity, for a tent of radius `ρ` at `1`.
  let A (ρ s : ℝ) (t : (mixedSpace K)ˣ) : ℂ :=
    max (ρ - dist t.val 1) 0 * X (t, 1) * (ideleModule (t, 1) ^ s : ℝ)
  obtain ⟨r, hr, hr_one, h_tent⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ ρ ≤ r,
      (∀ s : ℝ, Integrable (A ρ s) .haar) ∧ (0 < ρ → ∫ t, A ρ 1 t ∂.haar ≠ 0) :=
    exists_radius_tent_integral_ne_zero hX_cont (map_one X)
  have h_third : r / 3 ≤ r := div_le_self hr.le (by norm_num)
  obtain ⟨hA_int, hA_ne⟩ := h_tent (r / 3) h_third
  -- The integral at the finite places is the Euler product outside `T` times `κ ≠ 0`.
  obtain ⟨d, T, κ, hκ, h_tate⟩ := h.exists_level_tate_integral
  -- The theta sum of radius `r / 3` at an idele of module `l` is a number `i` depending only on
  -- `l`, up to an error of `C * l ^ δ` times the theta sum of radius `r`.
  let Θ (ρ : ℝ) (a : (mixedSpace K)ˣ × (𝔸f K)ˣ) : ℝ :=
    ∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * a).map val val)
  obtain ⟨h_discrete, δ, hδ, C, h_approx⟩ : DiscreteTopology (principalIdeles K) ∧
      ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ l > (0 : ℝ), ∃ i : ℝ,
        ∀ a, ideleModule a = l → |i - Θ (r / 3) a| ≤ C * l ^ δ * |Θ r a| :=
    exists_abs_sub_thetaSum_le r d hr hr_one
  -- As `a` and `c * a` have the same module, the main terms cancel in the difference.
  have h_diff (a : (mixedSpace K)ˣ × (𝔸f K)ˣ) : |Θ (r / 3) a - Θ (r / 3) (c * a)| ≤
      C * ideleModule a ^ δ * (|Θ r a| + |Θ r (c * a)|) :=
    abs_sub_le_mul_rpow_of_forall_exists_abs_sub_le h_approx (ideleModule_pos a) (by simp [hc_mod])
  -- Unfolding: the integral of `X Θ ideleModule ^ s` over the idele classes, also after a
  -- translation by an idele `g` of module one, is the product of the infinite and the finite part.
  let μ : Measure ((mixedSpace K)ˣ × (𝔸f K)ˣ) :=
    (principalIdeles K).quotMeasure (Measure.haar.prod .haar)
  have h_unfold {ρ : ℝ} (hρ : ρ ≤ r) {g : (mixedSpace K)ˣ × (𝔸f K)ˣ} (hg : ideleModule g = 1)
      {s : ℝ} (hs : 1 < s) :
      Integrable (fun a ↦ X g * X a * Θ ρ (g * a) * (ideleModule a ^ s : ℝ)) μ ∧
      ∫ a, X g * X a * Θ ρ (g * a) * (ideleModule a ^ s : ℝ) ∂μ =
        (∫ t, A ρ s t ∂.haar) * (eulerProd (heckeCoeff ψ T) s * κ) := by
    obtain ⟨hB_int, hB_eq⟩ := h_tate s hs
    exact integral_tsum_adelicTent_eq_integral_mul hX_principal hX_split ((h_tent ρ hρ).1 s)
      hB_int hB_eq hg
  have h_one {ρ : ℝ} (hρ : ρ ≤ r) {s : ℝ} (hs : 1 < s) :
      Integrable (fun a ↦ X a * Θ ρ a * (ideleModule a ^ s : ℝ)) μ ∧
      ∫ a, X a * Θ ρ a * (ideleModule a ^ s : ℝ) ∂μ =
        (∫ t, A ρ s t ∂.haar) * (eulerProd (heckeCoeff ψ T) s * κ) := by
    simpa only [map_one, one_mul] using h_unfold hρ (map_one ideleModule) hs
  -- Compare the translates by `1` and `c`: the difference `D` has integral `(X c - 1)` times the
  -- product above.
  let D (s : ℝ) (a : (mixedSpace K)ˣ × (𝔸f K)ˣ) : ℂ :=
    X c * X a * (Θ (r / 3) a - Θ (r / 3) (c * a)) * (ideleModule a ^ s : ℝ)
  have hD {s : ℝ} (hs : 1 < s) : Integrable (D s) μ ∧ ∫ a, D s a ∂μ =
      (X c - 1) * κ * (∫ t, A (r / 3) s t ∂.haar) * eulerProd (heckeCoeff ψ T) s := by
    obtain ⟨h_int_one, h_val_one⟩ := h_one h_third hs
    obtain ⟨h_int_c, h_val_c⟩ := h_unfold h_third hc_mod hs
    have h_eq : D s = fun a ↦ X c * (X a * Θ (r / 3) a * (ideleModule a ^ s : ℝ)) -
        X c * X a * Θ (r / 3) (c * a) * (ideleModule a ^ s : ℝ) :=
      funext fun a ↦ by ring
    rw [h_eq, integral_sub (h_int_one.const_mul _) h_int_c, integral_const_mul, h_val_one, h_val_c]
    exact ⟨(h_int_one.const_mul _).sub h_int_c, by ring⟩
  -- Thanks to the gain `ideleModule a ^ δ` in `h_diff`, the integral of `D σ` converges for some
  -- `σ < 1`.
  obtain ⟨σ, hσ, hσ_one⟩ : ∃ σ : ℝ, 1 - δ < σ ∧ σ < 1 := exists_between (sub_lt_self 1 hδ)
  have hD_fin : HasFiniteIntegral (D σ) μ := by
    have hs : 1 < σ + δ := by linarith
    refine hasFiniteIntegral_mul_sub_mul_rpow_of_abs_sub_le (u := fun a ↦ X c * X a)
      ideleModule_pos ?_ (h_unfold le_rfl hc_mod hs).1 h_diff
    simpa only [mul_assoc] using (h_one le_rfl hs).1.const_mul (X c)
  -- A Mellin integral that converges at two points is analytic between them.
  have hD_an : AnalyticAt ℝ (fun s ↦ ∫ a, D s a ∂μ) 1 := by
    obtain ⟨-, -, h_an⟩ :=
      analyticOnNhd_integral_mul_rpow ideleModule_pos (by fun_prop) hD_fin (hD one_lt_two).1
    exact h_an 1 ⟨hσ_one, one_lt_two⟩
  have hA_an : AnalyticAt ℝ (fun s ↦ ∫ t, A (r / 3) s t ∂.haar) 1 := by
    obtain ⟨-, -, h_an⟩ := analyticOnNhd_integral_mul_rpow (fun t ↦ ideleModule_pos (t, 1))
      (by fun_prop) (hA_int 0).hasFiniteIntegral (hA_int 2)
    exact h_an 1 ⟨one_pos, one_lt_two⟩
  -- Take for `F` the integral of `D` and for `G` the factor of the Euler product in `hD`.
  refine ⟨T, fun s ↦ ∫ a, D s a ∂μ, fun s ↦ (X c - 1) * κ * ∫ t, A (r / 3) s t ∂.haar, hD_an,
    analyticAt_const.fun_mul hA_an, ?_, fun s hs ↦ (hD hs).2⟩
  have h_const_ne : (X c - 1) * κ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hc) hκ
  exact mul_ne_zero h_const_ne (hA_ne (by positivity))

/-- Hecke's theorem at `s = 1`: let `ψ ≠ 1` be the finite part of a Hecke character of type `n`
(`IsHeckeOfType ψ n`) and `S` a finite set of finite places. Some function `F` of a real variable,
analytic at `1`, agrees with the partial `L`-function `eulerProd (heckeCoeff ψ S)` at all real
`s > 1` near `1`. -/
lemma exists_analyticAt_one_eulerProd (h : IsHeckeOfType ψ n) (hS : S.Finite) (hψ_ne : ψ ≠ 1) :
    ∃ F : ℝ → ℂ, AnalyticAt ℝ F 1 ∧
      ∀ᶠ s : ℝ in nhds 1, 1 < s → F s = eulerProd (heckeCoeff ψ S) s := by
  obtain ⟨S, rfl⟩ := hS.exists_finset_coe
  obtain ⟨T, F, G, hF, hG, hG_ne, h_eq⟩ := h.exists_analyticAt_one_mul_eulerProd hψ_ne
  -- Exchange the Euler factors at `T` for those at `S` and divide. With `P Q s` the product of
  -- `1 - ψ(ϖ_w) q_w ^ (-s)` over `w ∈ Q` (analytic and nonzero at `1` by `eulerProd_erase`), the
  -- function is `F s * P S s / (G s * P T s)`.
  let P (Q : Finset (FinPlace K)) (s : ℂ) : ℂ :=
    ∏ w ∈ Q, (1 - ψ (locIdele w (uniformizer w)) * w.q ^ (-s))
  choose hP_an hP_ne hP using
    eulerProd_erase fun w ↦ (h.norm_eq_one (locIdele w (uniformizer w))).le
  have h_den_an : AnalyticAt ℝ (fun s : ℝ ↦ G s * P T s) 1 := hG.fun_mul (hP_an T)
  have h_den_ne : G 1 * P T (1 : ℝ) ≠ 0 := mul_ne_zero hG_ne (hP_ne T)
  refine ⟨fun s ↦ F s * P S s / (G s * P T s),
    (hF.fun_mul (hP_an S)).fun_div h_den_an h_den_ne, ?_⟩
  filter_upwards [h_den_an.continuousAt.eventually_ne h_den_ne] with s h_den hs
  refine div_eq_of_eq_mul h_den ?_
  rw [h_eq s hs, heckeCoeff, heckeCoeff, hP T s hs, hP S s hs]
  ring

/-- Let `ψ ≠ 1` be the finite part of a Hecke character of type `n` (`IsHeckeOfType ψ n`: `ψ` has
open kernel and `ψ x * ∏ w, (Φ w x / ‖Φ w x‖) ^ n w = 1` for `x ∈ Kˣ`), and let `S` be a finite set
of finite places. The partial `L`-function `eulerProd (heckeCoeff ψ S)` is the Euler product
`∏ (1 - ψ(ϖ_v) * q_v ^ (-s))⁻¹` over `v ∉ S`, with `ϖ_v = uniformizer v`; its value at each `s ≥ 1`
is the limit of the product as `s' → s` with `s' > 1`. This function is continuous on `s ≥ 1`. -/
lemma continuousOn_eulerProd (h : IsHeckeOfType ψ n) (hS : S.Finite) (hψ_ne : ψ ≠ 1) :
    ContinuousOn (eulerProd (heckeCoeff ψ S)) (Set.Ici 1) := by
  -- `eulerProd` is the extension by continuity of `E`, which has a limit at every `s ≥ 1`: at
  -- `s = 1` because it agrees, to the right of `1`, with a function `F` analytic at `1`.
  obtain ⟨F, hF, hF_eq⟩ := h.exists_analyticAt_one_eulerProd hS hψ_ne
  let E (s : ℝ) : ℂ := exp (-∑' v : FinPlace K, log (1 + -(heckeCoeff ψ S v * v.q ^ (-s : ℂ))))
  have hE_eq {s : ℝ} (hs : 1 < s) : eulerProd (heckeCoeff ψ S) s = E s :=
    (eulerProd_eq_exp h.norm_heckeCoeff_le hs).1
  have hE_cont {s : ℝ} (hs : 1 < s) : ContinuousAt E s := by
    obtain ⟨-, -, h_log⟩ := eulerProd_eq_exp (h.norm_heckeCoeff_le (S := S)) hs
    exact h_log.cexp
  have hE_lim : Filter.Tendsto E (nhdsWithin 1 (Set.Ioi 1)) (nhds (F 1)) := by
    refine hF.continuousAt.continuousWithinAt.congr' (eventually_nhdsWithin_iff.mpr ?_)
    filter_upwards [hF_eq] with s h_eq hs
    rw [h_eq hs, hE_eq hs]
  refine continuousOn_extendFrom (by simp) fun s hs ↦ ?_
  obtain rfl | hs := (Set.mem_Ici.mp hs).eq_or_lt
  · exact ⟨F 1, hE_lim⟩
  · exact ⟨E s, (hE_cont hs).continuousWithinAt⟩

/-- Let `ψ ≠ 1` be the finite part of a Hecke character of type `n` (`IsHeckeOfType ψ n`), and let
`S` be a finite set of finite places. For some natural number `m`, the coefficients `heckeCoeff ψ S`
(the values of `ψ` at uniformisers) have mean `-m` over the primes of degree one outside `S`
(`HasPrimeDensity`: for `s → 1⁺`, `∑ heckeCoeff ψ S v * q ^ (-s) = -m * log (1 / (s - 1)) + O(1)`).
If `m = 0`, the partial `L`-function `eulerProd (heckeCoeff ψ S)` has no zero on real `s ≥ 1`, where
its value at `s = 1` is the limit of the Euler product as `s → 1⁺`. In the proof, `m` is the order
of vanishing at `1` of a function analytic at `1` that agrees with the `L`-function for `s > 1` near
`1`. -/
lemma exists_hasPrimeDensity_neg_natCast (h : IsHeckeOfType ψ n) (hS : S.Finite) (hψ_ne : ψ ≠ 1) :
    ∃ m : ℕ, (m = 0 → ∀ s : ℝ, 1 ≤ s → eulerProd (heckeCoeff ψ S) s ≠ 0) ∧
      HasPrimeDensity (heckeCoeff ψ S) (-m) := by
  -- By Hecke's theorem the `L`-function agrees, to the right of `1`, with a function `F` analytic
  -- at `1`. Write `F s = (s - 1) ^ m * f s` with `f 1 ≠ 0`.
  obtain ⟨F, hF, hF_eq⟩ := h.exists_analyticAt_one_eulerProd hS hψ_ne
  -- For `s > 1` the Euler product is an exponential, so `F` does not vanish identically near `1`.
  have h_ne_zero {s : ℝ} (hs : 1 < s) : eulerProd (heckeCoeff ψ S) s ≠ 0 := by
    rw [(eulerProd_eq_exp h.norm_heckeCoeff_le hs).1]
    exact exp_ne_zero _
  have hF_ne : ¬∀ᶠ s in nhds 1, F s = 0 := by
    intro h_zero
    obtain ⟨s, hs, h_eq, hs_zero⟩ :=
      ((frequently_gt_nhds (1 : ℝ)).and_eventually (hF_eq.and h_zero)).exists
    exact h_ne_zero hs ((h_eq hs).symm.trans hs_zero)
  obtain ⟨m, f, hf, hf_ne, hF_fac⟩ : ∃ (m : ℕ) (f : ℝ → ℂ), AnalyticAt ℝ f 1 ∧ f 1 ≠ 0 ∧
      ∀ᶠ s : ℝ in nhds 1, F s = (s - 1) ^ m • f s :=
    hF.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hF_ne
  -- The mean is `-m` once `(s - 1) ^ (-m)` times the `L`-function has a nonzero limit at `1⁺`.
  refine ⟨m, ?_, hasPrimeDensity_of_tendsto h.norm_heckeCoeff_le hf_ne ?_⟩
  · rintro rfl s hs
    obtain rfl | hs := hs.eq_or_lt
    · -- The `L`-function and `F` are continuous at `1` from the right, so agree at `1`.
      have h_one : F 1 = eulerProd (heckeCoeff ψ S) 1 :=
        tendsto_nhds_unique_of_eventuallyEq hF.continuousAt.continuousWithinAt
          ((h.continuousOn_eulerProd hS hψ_ne 1 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self)
          (eventually_nhdsWithin_iff.mpr hF_eq)
      have hF_one : F 1 = f 1 := by simpa using hF_fac.self_of_nhds
      rwa [← h_one, hF_one]
    · exact h_ne_zero hs
  · -- Just to the right of `1` that product is `f`.
    refine hf.continuousAt.continuousWithinAt.congr' (eventually_nhdsWithin_iff.mpr ?_)
    filter_upwards [hF_eq, hF_fac] with s h_eq h_fac hs
    have hs_ne : (s : ℂ) - 1 ≠ 0 := mod_cast sub_ne_zero.mpr (Set.mem_Ioi.mp hs).ne'
    rw [← h_eq hs, h_fac]
    simp [cpow_neg, hs_ne]

end IsHeckeOfType

end New

end HeckeContinuation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.AlbertBrauerHasseNoether
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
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

/-! ## The second inequality and equidistribution of primes in norm cosets -/

section SecondInequality

open _root_.Complex _root_.Module _root_.QuotientGroup _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Finset _root_.Finset _root_.DFunLike _root_.GRHReadable.New

attribute [local instance low] Fintype.ofFinite

/-- Let ψ and finitely many c_i be homomorphisms from a monoid to ℂ, with ψ(x) = 1 whenever no
c_i(x) is −1. Then ψ times the product of some of the c_i is trivial. -/
lemma New.exists_mul_prod_eq_one {G ι : Type*} [Monoid G] [Fintype ι] (ψ : G →* ℂ) (c : ι → G →* ℂ)
    (h : ∀ x : G, (∀ i : ι, c i x ≠ -1) → ψ x = 1) :
    ∃ T : Finset ι, ψ * T.prod c = 1 := by
  classical
  -- The product `∏ i, (1 + c i x)` vanishes unless `ψ x = 1`, so multiplying it by `ψ x` changes
  -- nothing. Expanded over subsets `T`, this is a linear relation between characters; by their
  -- independence the trivial character, the term `T = ∅` on the left, occurs on the right too.
  by_contra! hne
  have h_expand (x : G) : ∑ T : Finset ι, (T.prod c) x = ∏ i, (1 + c i x) := by
    simp [← powerset_univ, ← prod_one_add]
  have hψ (x : G) : ∏ i, (1 + c i x) = ψ x * ∏ i, (1 + c i x) := by grind [prod_eq_zero_iff]
  have h_coeffs : ∑ T : Finset ι, Finsupp.single (T.prod c) (1 : ℂ) =
      ∑ T : Finset ι, Finsupp.single (ψ * T.prod c) 1 :=
    linearIndependent_monoidHom G ℂ (funext fun x ↦ by simpa [← mul_sum, ← h_expand] using hψ x)
  -- The coefficient of `1` is zero on the right; on the left it counts the `T` with product `1`.
  have h_prod_ne_one : ∀ ⦃T : Finset ι⦄, T.prod c ≠ 1 := by
    simpa [Finsupp.single_apply, hne] using DFunLike.congr_fun h_coeffs 1
  exact h_prod_ne_one prod_empty

variable {K : Type*}
  (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  {W : Subgroup (𝔸f K)ˣ} (hW_open : W.IsOpen)
  (hW_pos : ∀ x : Kˣ, IsTotallyPositive x.val → principalIdele (x : Kˣ) ∈ W)

include hW_open hW_pos

/-- Let `W` be an open subgroup of the finite ideles (`hW_open`) containing the principal ideles of
the totally positive elements (`hW_pos`), and `f` a character of the quotient by `W`, written
additively (so `f = 0` is the trivial character). The mean of `f` at the uniformiser ideles
(`New.HasPrimeDensity`, Dirichlet density over the finite places) is `1 - m` if `f = 0` and `-m`
otherwise, for some natural number `m`. -/
lemma New.exists_hasPrimeDensity_addChar_uniformizer (f : AddChar (Additive ((𝔸f K)ˣ ⧸ W)) ℂ) :
    ∃ m : ℕ,
      HasPrimeDensity (fun v : FinPlace K ↦ f (Additive.ofMul ⟦locIdele v (uniformizer v)⟧))
        ((if f = 0 then 1 else 0) - m) := by
  split_ifs with hf
  · -- The trivial character is `1` everywhere, with mean `1`.
    exact ⟨0, by simp_all [hasPrimeDensity_const]⟩
  let ψ : (𝔸f K)ˣ →* ℂ := f.toMonoidHom.comp (mk' W)
  have hW : W ≤ ψ.ker := le_comap_mk' W f.toMonoidHom.ker
  -- Let `Φ w` be the embedding into `ℂ` at the infinite place `w`. On `Kˣ`, `ψ` is trivial where no
  -- `Φ w x / |Φ w x|` is `-1`, so it is the inverse of a product of some of these characters: `ψ`
  -- is a Hecke character of a type with entries 0 and 1.
  let sgn (w : NumberField.InfinitePlace K) : Kˣ →* ℂ :=
    { toFun x := Φ w x.val / ‖Φ w x‖
      map_one' := by simp
      map_mul' := by simp [field] }
  have h_pos (x : Kˣ) (hx : ∀ w : NumberField.InfinitePlace K, sgn w x ≠ -1) :
      IsTotallyPositive x.val := by
    intro φ
    refine lt_of_not_ge fun h_neg ↦ hx (.mk (ofRealHom.comp φ)) ?_
    simp [sgn, Φ, abs_of_nonpos h_neg, IsSelfAdjoint, ext_iff]
  obtain ⟨T, hT⟩ :
      ∃ T : Finset (NumberField.InfinitePlace K), ψ.comp principalIdele * T.prod sgn = 1 :=
    exists_mul_prod_eq_one _ sgn fun x hx ↦ hW (hW_pos x (h_pos x hx))
  have h_hecke : IsHeckeOfType ψ.toHomUnits (piecewise T 1 0) := by
    -- The kernel of `ψ` contains the open subgroup `W`, and on `Kˣ` the product of `ψ` and the
    -- `sgn w` with `w ∈ T` is `1` (`hT`).
    refine ⟨by simpa [ψ.ker_toHomUnits] using isOpen_mono hW hW_open, ?_⟩
    simp_all [sgn, piecewise, ext_iff]
  have h_ne : ψ.toHomUnits ≠ 1 := by
    refine fun h_one ↦ hf (AddChar.ext _ _ (Quot.ind fun a ↦ ?_))
    exact congrArg Units.val (DFunLike.congr_fun h_one a)
  -- A non-trivial Hecke character has mean `-m` at the uniformisers, for some `m : ℕ`.
  obtain ⟨m, -, hm⟩ := h_hecke.exists_hasPrimeDensity_neg_natCast Set.finite_empty h_ne
  have hψ_apply (a : (𝔸f K)ˣ) : ψ a = f (Additive.ofMul ⟦a⟧) := rfl
  exact ⟨m, by simpa [heckeCoeff, hψ_apply] using hm⟩

omit hW_pos in
/-- Let `L / K` be Galois and `W` an open subgroup of finite index of the finite ideles of `K` that
contains the norms from `L` (`h_norm`). If each character `f` of the quotient by `W` has mean `d f`
at the uniformiser ideles, then the index of `W` is at most `Re (∑ f, [L : K] * d f)`. -/
lemma index_re_le_sum_of_hasPrimeDensity [FiniteIndex W]
    (h_norm : ∀ y : (𝔸f L)ˣ, Units.map (adeleNorm K L) y ∈ W)
    (d : AddChar (Additive ((𝔸f K)ˣ ⧸ W)) ℂ → ℂ)
    (hd : ∀ f : AddChar (Additive ((𝔸f K)ˣ ⧸ W)) ℂ,
      HasPrimeDensity (fun v : FinPlace K ↦ f (Additive.ofMul ⟦locIdele v (uniformizer v)⟧))
        (d f)) :
    (W.index : ℂ).re ≤ (∑ f : AddChar (Additive ((𝔸f K)ˣ ⧸ W)) ℂ, (finrank K L : ℂ) * d f).re := by
  classical
  -- `D v`: the primes above `v` of the same norm; `#(D v)` has mean 1.
  let D (v : FinPlace K) : Set (FinPlace L) := {w : FinPlace L | w.below K = v ∧ w.q = v.q}
  -- The Galois group permutes the primes above `v` transitively, so there are at most `[L : K]`.
  have h_card (v : FinPlace K) : (D v).ncard ≤ finrank K L := by
    rcases (D v).eq_empty_or_nonempty with hD | ⟨w, rfl, -⟩
    · simp [hD]
    grw [← IsGalois.card_aut_eq_finrank,
      ← Finite.card_range_le fun g : Gal(L/K) ↦ w.comap (g : L →+* L)]
    exact Set.ncard_le_ncard fun u ⟨hu_below, _⟩ ↦ w.exists_gal_comap_eq hu_below.symm
  -- Write `ϖ_v = locIdele v (uniformizer v)` for the uniformiser idele at `v`. If `W` holds the
  -- units at `v` and `w ∈ D v`, then `ϖ_v` is the norm of `ϖ_w` up to a unit.
  have h_mem : ∀ᶠ v in .cofinite, (D v).Nonempty → locIdele v (uniformizer v) ∈ W := by
    filter_upwards [eventually_unramified (mk' W) (by simpa)] with v h_unit ⟨w, hw, hq⟩
    subst hw
    specialize h_unit (uniformizer _ / localNorm K w (uniformizer w))
    simp_all [v_localNorm (f := 1), ← adeleNorm_locIdele, (eq_one_iff _).mpr]
  -- For almost all `v`, `[W] * #(D v) ≤ [L : K] * ∑ f, f(ϖ_v)` with `[W]` the index: the sum is
  -- `[W]` if `ϖ_v ∈ W` and `0` otherwise. Compare the densities of the two sides.
  refine (hasPrimeDensity_card_degree_one L W.index).re_le_re (.sum (fun _ ↦ finrank K L) hd)
    (h_mem.mono fun v hv _ ↦ ?_)
  rcases (D v).eq_empty_or_nonempty with hD | hD
  · simp_all [D, ← mul_sum, sum_apply_eq_ite, apply_ite, mul_nonneg]
  · have h_mul : (W.index : ℝ) * (D v).ncard ≤ finrank K L * W.index := by grw [h_card, mul_comm]
    simpa [(eq_one_iff _).mpr (hv hD), index, mul_comm, D] using h_mul

/-- Let `L / K` be Galois and `W` an open subgroup of the finite ideles of `K` (`hW_open`) that
contains the totally positive principal ideles (`hW_pos`) and the norms from `L` (`h_norm`). A
character `f` of the quotient by `W` has mean `1` at the uniformiser ideles if it is trivial
(`f = 0`), and mean `0` otherwise. -/
lemma hasPrimeDensity_addChar_uniformizer_of_adeleNorm_mem
    (h_norm : ∀ y : (𝔸f L)ˣ, Units.map (adeleNorm K L) y ∈ W)
    (f : AddChar (Additive ((𝔸f K)ˣ ⧸ W)) ℂ) :
    HasPrimeDensity (fun v : FinPlace K ↦ f (Additive.ofMul ⟦locIdele v (uniformizer v)⟧))
      (if f = 0 then 1 else 0) := by
  classical
  have h_fin : FiniteIndex W := finiteIndex_idele_subgroup_of_isOpen W hW_open hW_pos
  -- The means are `1 - m g` or `-m g` with `m g : ℕ`, and the positive index is at most their sum
  -- times `[L : K]`, so every `m g` vanishes.
  choose m hm using exists_hasPrimeDensity_addChar_uniformizer (K := K) hW_open hW_pos
  have h_le : (W.index : ℂ).re ≤
      (∑ g, (finrank K L : ℂ) * ((if g = 0 then 1 else 0) - m g)).re :=
    index_re_le_sum_of_hasPrimeDensity L hW_open h_norm _ hm
  have h_pos : (0 : ℝ) < (∑ g, (finrank K L : ℂ) * ((if g = 0 then 1 else 0) - m g)).re :=
    (Nat.cast_pos.mpr Nat.card_pos).trans_le h_le
  have hm0 (g : AddChar (Additive ((𝔸f K)ˣ ⧸ W)) ℂ) : m g = 0 := by
    simp_all [← Nat.cast_sum, ← mul_sum, finrank_pos]
  simpa [hm0 f] using hm f

/-- Let `L / K` be Galois and `W` an open subgroup of the finite ideles of `K` (`hW_open`) that
contains the totally positive principal ideles (`hW_pos`) and the norms from `L` (`h_norm`). Then
the index of `W` is at most `[L : K]`. -/
lemma index_le_finrank_of_adeleNorm_mem
    (h_norm : ∀ y : (𝔸f L)ˣ, Units.map (adeleNorm K L) y ∈ W) :
    W.index ≤ finrank K L := by
  have h_fin : FiniteIndex W := finiteIndex_idele_subgroup_of_isOpen W hW_open hW_pos
  simpa using index_re_le_sum_of_hasPrimeDensity L hW_open h_norm _
    (hasPrimeDensity_addChar_uniformizer_of_adeleNorm_mem L hW_open hW_pos h_norm)

/-- Let `L / K` be Galois and `W` an open subgroup of the finite ideles of `K` (`hW_open`) that
contains the totally positive principal ideles (`hW_pos`) and the norms from `L` (`h_norm`). Then
every coset `a W` contains the uniformiser ideles of infinitely many primes `v` of prime norm
`v.q`. -/
lemma New.frequently_prime_uniformizer_div_mem_of_adeleNorm_mem
    (h_norm : ∀ y : (𝔸f L)ˣ, Units.map (adeleNorm K L) y ∈ W) (a : (𝔸f K)ˣ) :
    ∃ᶠ v : FinPlace K in Filter.cofinite, v.q.Prime ∧ locIdele v (uniformizer v) / a ∈ W := by
  classical
  have h_fin : FiniteIndex W := finiteIndex_idele_subgroup_of_isOpen W hW_open hW_pos
  -- With `ϖ_v` the uniformiser idele at `v`, `∑ f, f(ϖ_v / a)` has mean 1. If the claim failed,
  -- this sum would vanish for almost all `v` of prime norm, so its mean would be 0.
  intro h_not
  refine ((HasPrimeDensity.sum (fun f ↦ f (.ofMul a⁻¹))
      (hasPrimeDensity_addChar_uniformizer_of_adeleNorm_mem L hW_open hW_pos h_norm)).re_le_re
      (hasPrimeDensity_const 0) (h_not.mono ?_)).not_gt (by simp)
  simp +contextual [← map_add_eq_mul, sum_apply_eq_ite, neg_add_eq_sub, eq_iff_div_mem, sub_eq_zero]

/-- The second inequality of class field theory, with equidistribution. Let `L / K` be Galois and
`W` an open subgroup of the finite ideles of `K` (`hW_open`) containing the principal ideles of the
totally positive elements (`hW_pos`) and the norms of finite ideles of `L` (`h_norm`). Then (a)
`W` has finite index at most `[L : K]`, and (b) each coset `a W` contains the uniformiser ideles of
infinitely many primes of prime norm: `frequently_prime_uniformizer_div_mem_of_adeleNorm_mem`. -/
lemma New.second_inequality (h_norm : ∀ y : (𝔸f L)ˣ, Units.map (adeleNorm K L) y ∈ W) :
    FiniteIndex W ∧
    W.index ≤ finrank K L ∧
    ∀ a : (𝔸f K)ˣ, ∃ᶠ v : FinPlace K in Filter.cofinite,
      v.q.Prime ∧ locIdele v (uniformizer v) / a ∈ W :=
  ⟨finiteIndex_idele_subgroup_of_isOpen W hW_open hW_pos,
    index_le_finrank_of_adeleNorm_mem L hW_open hW_pos h_norm,
    frequently_prime_uniformizer_div_mem_of_adeleNorm_mem L hW_open hW_pos h_norm⟩

end SecondInequality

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

attribute [local simp] _root_.GRHReadable.New.map_adeleNorm_principalIdele
/-- The kernel of the local symbol consists of local norms. Let L be the field cut out by χ, let w
be a finite place of L over the place v = `w.below K` of K, and let x be a unit of the completion
K_v of K at v with `χ (artinAt Γ v x)` trivial. Then there is a unit y of the completion
`LocField w` of L at w whose local norm to K_v is x. -/
lemma exists_localNorm_of_abelianLift_artinAt {w : FinPlace L} {x : (LocField (w.below K))ˣ}
    (hx : abelianLift χ (artinAt Γ (w.below K) x) = 1) :
    ∃ y : (LocField w)ˣ, localNorm K w y = x := by
  rw [w.isPlaceOver_placeOver.isPlaceOver_below.abelianLift_artinAt] at hx
  -- Inside the decomposition group, `χ` kills exactly the elements that come from `Gal(Ω/L)`.
  have h_ker (g : decompGroup Γ (placeOver w)) :
      (χ : Γ → QZ) g = 0 ↔ ∃ g' : decompGroup (ker χ) (placeOver w), (ker χ).subtype g' = g := by
    aesop
  exact (w.isPlaceOver_placeOver.isNormCompatible (ker χ).subtype 1 (fun _ _ ↦ rfl)
    (IsScalarTower.algebraMap_apply K L Ω)).exists_localNorm_eq
    (χ := QZChar.comap (subgroupIncl _) χ) h_ker hx

open _root_.NumberField.InfinitePlace _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.SUnit _root_.GRHReadable.New.DiscreteModule _root_.MulSemiringAction _root_.GRHReadable.Function _root_.Function

/-- Let f : E → G be a homomorphism to a commutative group, J, N subgroups of G with f(E)·J = G,
and U = f⁻¹J. Then [G : f(E)(N ∩ J)] · [U : U ∩ f⁻¹N] = [J : J ∩ N]. -/
lemma relIndex_mul_index_sup {E G : Type*} [Group E] [CommGroup G] {f : E →* G} {J N : Subgroup G}
    {U : Subgroup E} (h_top : f.range ⊔ J = ⊤) (h_mem : ∀ {x : E}, f x ∈ J ↔ x ∈ U) :
    (N.comap f).relIndex U * (f.range ⊔ N ⊓ J).index = N.relIndex J := by
  -- The tower formula for the subgroups `N ⊓ J ≤ (N ⊓ J ⊔ f.range) ⊓ J ≤ J`; its two steps
  -- are the two factors on the left.
  obtain rfl : J.comap f = U := Subgroup.ext fun _ ↦ h_mem
  -- Upper step: joining `J` to `N ⊓ J ⊔ f.range` gives all of `G`.
  have h_relIndex_upper : (N ⊓ J ⊔ f.range).relIndex J = (f.range ⊔ N ⊓ J).index := by
    rw [← relIndex_sup_left J, sup_comm (N ⊓ J), sup_assoc, sup_of_le_right (inf_le_right (a := N)),
      h_top, relIndex_top_right]
  -- Lower step: by the modular law the middle group is `N ⊓ J ⊔ f.range ⊓ J`, and
  -- `f.range ⊓ J` is the image of `U`.
  have h_relIndex_lower :
      (N ⊓ J).relIndex ((N ⊓ J ⊔ f.range) ⊓ J) = (N.comap f).relIndex (J.comap f) := by
    rw [sup_inf_assoc_of_le _ inf_le_right, relIndex_sup_left, ← map_comap_eq, ← relIndex_comap,
      N.comap_inf, inf_relIndex_right]
  rw [← h_relIndex_upper, ← h_relIndex_lower, relIndex_inf_mul_relIndex,
    inf_of_le_left le_sup_left, inf_relIndex_right]

omit [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] in
/-- Index of the norms among the `S`-units. Let `L / K` be Galois of prime degree `l`, `S` a finite
set of places of `K` containing the ramified ones such that the principal ideles and the ideles that
are units off `S` generate all ideles (`h_gen`), and `T` the places above `S`. Then
`([E_S : N E_T] * l) ^ (l - 1) * l ^ (#T + r_L) = (l ^ l) ^ (#S + r_K)`, with `[E_S : N E_T]` the
index of the norms of the `T`-units in the `S`-units and `r` the number of infinite places. -/
lemma relIndex_norm_unit_pow [IsGalois K L] {l : ℕ} (hl : l.Prime) (hL : Module.finrank K L = l)
    {S : Set (FinPlace K)} (hS : S.Finite) (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    (h_unr : ∀ w : FinPlace L, w.below K ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    {T : Set (FinPlace L)} (hT : T = FinPlace.comap (algebraMap K L) ⁻¹' S) :
    (((T.unit L).map (Units.map (Algebra.norm K))).relIndex (S.unit K) * l) ^ (l - 1) *
        l ^ (T.ncard + Fintype.card (InfinitePlace L)) =
      (l ^ l) ^ (S.ncard + Fintype.card (InfinitePlace K)) := by
  have : Fact l.Prime := ⟨hl⟩
  -- Dirichlet: the rank of the `S`-units is `#S` plus the number of infinite places minus one.
  obtain ⟨finite_S, rank_S⟩ := dirichlet_unit_theorem hS
  obtain ⟨finite_T, rank_T⟩ := dirichlet_unit_theorem (S := T)
    (by simpa [hT] using tendsto_place_comap_cofinite _ hS.compl_mem_cofinite)
  -- Tate's index formula suffices, as the indices `#(A / l A) / #A[l]` in it are `l ^ rank A`.
  suffices h_tate_index :
      ((T.unit L).map (Units.map (Algebra.norm K))).relIndex (S.unit K) ^ (l - 1) *
          cokerKerIndex (l : Module.End ℤ (Additive (T.unit L))) =
        cokerKerIndex (l : Module.End ℤ (Additive (S.unit K))) ^ l by
    simp only [cokerKerIndex_eq_pow_finrank, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_inj]
      at h_tate_index
    rw [← rank_S, ← rank_T, mul_pow, pow_succ, mul_mul_mul_comm, h_tate_index, pow_right_comm,
      pow_sub_one_mul hl.ne_zero, pow_succ]
  subst hT
  -- Off `S` the valuations of `L` extend those of `K`, as there is no ramification.
  have h_val {w : FinPlace L} (hw : w.below K ∉ S) (x : K) :
      (w.below K).valuation K x = w.valuation L (algebraMap K L x) := by
    simpa [h_unr w hw, (w.comap _).ne_bot, ramificationIdx'_eq_ramificationIdx]
      using (w.below K).valuation_liesOver L (K := K) w x
  refine tate_index_formula_norm l hL _ (S.unit K) ?_ ?_ ?_ cokerKerIndex_eq_pow_finrank.left
  · -- An element of `K` is an `S`-unit exactly when it is one in `L`.
    ext
    simp +contextual [Set.unit, (FinPlace.comap_surjective (algebraMap K L)).forall, h_val,
      Subgroup.copy]
  · -- The Galois group permutes the places that are not above `S`.
    intro g y hy w hw
    rw [← g.toAlgHom.comp_algebraMap] at hw
    -- The goal is over `LocField w` with the Galois action on units, the lemmas over the completion
    -- with ring homomorphisms; the two forms agree by unfolding.
    erw [← v_algebraMap_eq_valuation, ← locMap_algebraMap g.toRingHom rfl,
      v_locMap_eq_of_surjective _ _ g.surjective, v_algebraMap_eq_valuation, hy _ hw]
  · -- Let the divisor of `z` off `S` be invariant. The idele `a` of `K` with orders those of the
    -- norm of `z` divided by the degree has that divisor, and is principal off `S`.
    intro z hz
    let n : (𝔸f K)ˣ := principalIdele (z.map (norm K))
    obtain ⟨a, ha⟩ := exists_idele_eq_uniformizer_zpow
      (fun v ↦ (Valued.v (n.val v)).log / Nat.card Gal(L/K))
      ((finite_setOf_valued_val_ne_one n).subset fun v ↦ mt fun hv ↦ by simp [hv])
    obtain ⟨x, hx⟩ : ∃ x : Kˣ, ∀ v ∉ S, v.valuation K x.val = Valued.v (a.val v) :=
      exists_valuation_eq_of_mem_sup (h_gen.ge (mem_top a))
    refine ⟨x, fun w hw ↦ ?_⟩
    have h_conj (g : Gal(L/K)) : w.valuation L (g z) = w.valuation L z := by
      simpa [div_eq_iff] using hz g w hw
    simp [← h_val hw, hx _ hw, h_val hw, ha, n, norm_eq_prod_automorphisms, h_conj]

/-- The tuple of the local symbols `χ ∘ artinAt Γ v` at the places `v` of a finite set `S` of
finite places of `K`, as a homomorphism on the finite ideles of `K`; each symbol takes its values in
its range. -/
noncomputable def localSymbols (χ : QZChar Γ) (S : Finset (FinPlace K)) :
    (𝔸f K)ˣ →* (i : S) → ((abelianLift χ).comp (artinAt Γ i)).range :=
  MonoidHom.pi fun v : SetLike.coe S ↦
    ((abelianLift χ).comp (artinAt Γ v.val)).rangeRestrict.comp (ideleAt v.val)

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ArtinReciprocity
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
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

omit [TopologicalSpace Γ] in
/-- Let `s` be in the inertia group of `A` and send `ζ` (with `ζ ≡ 1` and `ζ ≠ 1`) to `ζ ^ a`. For
a unit `w` of `A` and `y = (ζ - 1) * w`, the quotient `s • y / y` is `≡ a` modulo the maximal
ideal. -/
lemma valuation_smul_div_sub_natCast_lt_one {A : ValuationSubring Ω} {s : Γ}
    (hs : s ∈ inertiaGroup Γ A) {ζ w : Ω} {a : ℕ} (hζ : ζ ≠ 1) (hζ_cong : A.valuation (ζ - 1) < 1)
    (ha : s • ζ = ζ ^ a) (hw : A.valuation w = 1) :
    A.valuation (s • ((ζ - 1) * w) / ((ζ - 1) * w) - a) < 1 := by
  have h_mem (x : Ω) (hx : A.valuation (x - 1) < 1) :
      Units.mk0 x (fun h0 : x = 0 ↦ hx.ne (by simp [h0])) ∈ A.principalUnitGroup := hx
  -- The elements `≡ 1` form a group, which holds `ζ` and `s • w / w`.
  have h_term (i : ℕ) : A.valuation (ζ ^ i * (s • w / w) - 1) < 1 := by
    simpa [ValuationSubring.mem_principalUnitGroup_iff] using
      mul_mem (pow_mem (h_mem ζ hζ_cong) i) (h_mem _ (valuation_smul_div_sub_one_lt_one hs hw))
  -- The quotient is `(ζ ^ a - 1) / (ζ - 1) * (s • w / w)`, a sum of `a` such elements.
  have h_sum :
      s • ((ζ - 1) * w) / ((ζ - 1) * w) - a = ∑ i ∈ Finset.range a, (ζ ^ i * (s • w / w) - 1) := by
    simp [geom_sum_eq hζ, ← Finset.sum_mul, mul_div_mul_comm, smul_sub, ha]
  rw [h_sum]
  exact A.valuation.map_sum_lt one_ne_zero fun i _ ↦ h_term i

/-- A homomorphism `F` from `ℚˣ` to a monoid that is `1` at every prime and not `1` at `-1` is `1`
exactly at the positive rationals. -/
lemma map_eq_one_iff_pos {M : Type*} [Monoid M] (F : ℚˣ →* M)
    (h_prime : ∀ p : ℕ, p.Prime → ∀ h0 : (p : ℚ) ≠ 0, F (Units.mk0 p h0) = 1) (h_neg : F (-1) ≠ 1)
    (x : ℚˣ) :
    F x = 1 ↔ 0 < x.val := by
  -- `F` is `1` at every natural number, by induction on the prime factorisation.
  have h_nat : ∀ (n : ℕ) (h0 : (n : ℚ) ≠ 0), F (Units.mk0 n h0) = 1 :=
    recOnMul nofun (by simp) h_prime (by simp +contextual)
  -- A rational number times its denominator is its sign times a natural number.
  have h_sign : x * .mk0 x.val.den (by simp) =
      (if 0 < x.val then 1 else -1) * .mk0 x.val.num.natAbs (by simp) := by
    aesop (add simp [abs, le_of_lt])
  have h_val : F x = F (if 0 < x.val then 1 else -1) := by
    simpa only [F.map_mul, h_nat, mul_one] using congrArg F h_sign
  simp [h_val, apply_ite F, h_neg]

/-- The tame symbol at the place `v` of an odd prime `q = v.q` of `ℚ`. Let `ξ` be a character of
`Gal(Ω/ℚ)` whose kernel is that of the cyclotomic character modulo `q`, `ζ` a primitive `q`-th root
of unity with `ζ ≡ 1` at `placeOver v`, and `η` a unit there with `((ζ - 1) η) ^ (q - 1) = q`. For
`x ∈ ℚˣ` a unit at `v` equal to the integer `k` and `g ∈ Gal(Ω/ℚ)`, `ξ` of the local Artin symbol
of `x` is `ξ g` exactly when `k` is the cyclotomic character modulo `q` of `g`. -/
lemma abelianLift_artinAt_eq_toHom_iff_of_tame {ξ : QZChar Gal(Ω/ℚ)} {v : FinPlace ℚ}
    [Fact v.q.Prime] (hξ : ker ξ = cycloGalGroup v.q) (hq : 2 < v.q)
    (h_unif : IsUniformiser (placeOver v) (v.q : ℚ)) {ζ η : Ω} (hζ : IsPrimitiveRoot ζ v.q)
    (hζ_cong : (placeOver v).valuation (ζ - 1) < 1) (hη_unit : (placeOver v).valuation η = 1)
    (h_root : ((ζ - 1) * η) ^ (v.q - 1) = algebraMap ℚ Ω v.q) (k : ℤ) (g : Gal(Ω/ℚ)) (x : ℚˣ)
    (hu : v.valuation ℚ x = 1) (hx : x.val = k) :
    abelianLift ξ (artinAt Gal(Ω/ℚ) v (ideleAt v (principalIdele x))) = toHom ξ g ↔
      k = (cyclotomicCharMod Ω v.q g).val := by
  have h_over : IsPlaceOver (placeOver v) v := v.isPlaceOver_placeOver
  have hu_idele : Valued.v (ideleAt v (principalIdele x)).val = 1 :=
    (v_algebraMap_eq_valuation _).trans hu
  -- The symbol of `x` at `v` is the class of an element `s` of the inertia group.
  obtain ⟨s, hs, hs_art⟩ : ∃ s : decompGroup Gal(Ω/ℚ) (placeOver v),
      s.val ∈ inertiaGroup Gal(Ω/ℚ) (placeOver v) ∧
        localArtin Gal(Ω/ℚ) (placeOver v) v (ideleAt v (principalIdele x)) = s :=
    h_over.exists_mem_inertiaGroup_localArtin_eq (Γ := Gal(Ω/ℚ)) hu_idele
  -- With `y = (ζ - 1) * η` and `s • ζ = ζ ^ a`, the quotient `s • y / y` is `≡ k` by the tame
  -- symbol and `≡ a` by direct computation. So `q` divides `k - a`.
  let a : ℕ := (cyclotomicCharMod Ω v.q s.val : ZMod v.q).val
  let y : Ω := (ζ - 1) * η
  have h_k : (placeOver v).valuation (s.val • y / y - algebraMap ℚ Ω k) < 1 := by
    refine (h_over.valuation_sub_lt_one_iff_of_localArtin_eq h_unif hu_idele hs_art h_root
      (x := k)).mp ?_
    -- The side condition says that the component of the idele of `x` at `v` is `k`.
    simp [ideleAt, principalIdele, hx]
  have h_a : (placeOver v).valuation (s.val • y / y - a) < 1 :=
    valuation_smul_div_sub_natCast_lt_one hs (hζ.ne_one hq.le) hζ_cong
      (smul_eq_pow_cyclotomicCharMod s.val hζ.pow_eq_one) hη_unit
  have h_sub_lt : (placeOver v).valuation (algebraMap ℤ Ω (k - a)) < 1 := by
    simpa using map_sub_lt _ h_a h_k
  have h_mem : algebraMap ℤ (𝓞 ℚ) (k - a) ∈ v.asIdeal := (h_over _).mp h_sub_lt
  -- The absolute norm of `v` is `q`, and the norm of the integer `k - a` is `k - a`.
  have h_norm : Algebra.norm ℤ (algebraMap ℤ (𝓞 ℚ) (k - a)) = k - a := by
    rw [Algebra.norm_algebraMap]
    simp [RingOfIntegers.rank]
  have h_dvd : (v.q : ℤ) ∣ k - a := by
    have h_norm_dvd := Ideal.absNorm_dvd_norm_of_mem h_mem
    rw [h_norm] at h_norm_dvd
    simpa using h_norm_dvd
  have h_cyc : (cyclotomicCharMod Ω v.q s.val).val = k := by
    simpa [a] using (intCast_eq_intCast_iff_dvd_sub (a : ℤ) k v.q).mpr h_dvd
  have h_sym : abelianLift ξ (artinAt Gal(Ω/ℚ) v (ideleAt v (principalIdele x))) = toHom ξ s :=
    congrArg (abelianLift ξ) (h_over.artinAt_eq_of_localArtin_eq hs_art)
  calc abelianLift ξ (artinAt Gal(Ω/ℚ) v (ideleAt v (principalIdele x))) = toHom ξ g
        ↔ toHom ξ s = toHom ξ g := by rw [h_sym]
    _ ↔ cyclotomicCharMod Ω v.q s.val = cyclotomicCharMod Ω v.q g := by
        rw [(toHom ξ).eq_iff, ← ker, hξ, ← MonoidHom.eq_iff]
    _ ↔ k = (cyclotomicCharMod Ω v.q g).val := by rw [Units.ext_iff, h_cyc]

/-! ### The law in general -/

/-- For a prime `l` and `a > 1` there is a prime `p > 2`, not dividing `a`, such that `l` divides
the order of `a` modulo `p`. -/
lemma exists_prime_dvd_orderOf {l a : ℕ} (hl : l.Prime) (ha : 1 < a) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ IsUnit (a : ZMod p) ∧ l ∣ orderOf (a : ZMod p) := by
  -- Take a prime factor `p` of the cyclotomic value `Φ_N (a)`, where `N = l (l + 1)`.
  let N : ℕ := l * (l + 1)
  have hN : 1 < N := one_lt_mul'' hl.one_lt (by simp [hl.pos])
  have hN_ne : N ≠ 0 := hN.ne_bot
  have h_eval_gt : a - 1 < ((cyclotomic N ℤ).eval ↑a).natAbs :=
    sub_one_lt_natAbs_cyclotomic_eval hN ha.ne'
  obtain ⟨p, hp, hp_dvd⟩ := exists_prime_and_dvd (n := ((cyclotomic N ℤ).eval ↑a).natAbs) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  -- Modulo `p` the order of `a` is the part `m` of `N` prime to `p`; in particular `m < p`.
  let m : ℕ := ordCompl[p] N
  have m_pos : 0 < m := ordCompl_pos p hN_ne
  have : NeZero (↑m : ZMod p) := .of_not_dvd (ZMod p) (not_dvd_ordCompl hp hN_ne)
  have h_root : (cyclotomic (p ^ N.factorization p * m) (ZMod p)).IsRoot (a : ℤ) := by
    refine (cyclotomic.eval_apply (a : ℤ) _ (algebraMap ℤ (ZMod p))).trans <| ?_
    rwa [eq_intCast, intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd, ordProj_mul_ordCompl_eq_self]
  have h_prim : IsPrimitiveRoot (a : ZMod p) m := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp
    (mod_cast h_root)
  have m_lt : m < p := h_prim.eq_orderOf.trans_lt (orderOf_lt hp.one_lt _)
  -- If `p` divided `l`, then `l + 1` would divide `m`, and `l < m < p ≤ l`.
  have h_not_dvd : ¬p ∣ l := fun hpl ↦ by
    have h_succ : l + 1 ∣ m := dvd_ordCompl_of_dvd_not_dvd (dvd_mul_left (l + 1) l) fun h ↦ by
      simpa [hp.ne_one] using dvd_sub h hpl
    linarith [le_of_dvd m_pos h_succ, le_of_dvd hl.pos hpl]
  have h_dvd : l ∣ m := dvd_ordCompl_of_dvd_not_dvd (dvd_mul_right l (l + 1)) h_not_dvd
  have hp_two_lt : 2 < p := (hl.two_le.trans (le_of_dvd m_pos h_dvd)).trans_lt m_lt
  exact ⟨p, hp, hp_two_lt, h_prim.isUnit m_pos.ne', by rwa [← h_prim.eq_orderOf]⟩

/-- The local symbol `χ (Art_v x)` is trivial at almost all places: there `χ` is unramified and `x`
is a unit. -/
lemma finite_mulSupport_abelianLift_artinAt (χ : QZChar Γ) (x : Kˣ) :
    (Function.mulSupport fun v : FinPlace K ↦
      abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x)))).Finite := by
  have h_unr : ∀ᶠ v : FinPlace K in .cofinite, inertiaGroup Γ (placeOver v) ≤ ker χ :=
    (finite_ramified (isOpen_ker χ)).mono fun v hv ↦ hv _ (FinPlace.isPlaceOver_placeOver v)
  exact (h_unr.and (finite_setOf_valued_val_ne_one (principalIdele x))).mono fun v hv ↦
    ((FinPlace.isPlaceOver_placeOver v).artinAt_units_trivial_iff_inertiaGroup_le χ).mpr hv.left _
      hv.right

/-- Let `c` be an element of an additive monoid whose order divides `i`. If, for every prime
`l ∣ n`, no `a • n • c` with `a` prime to `l` vanishes, then `n ∣ i`. -/
lemma _root_.GRHReadable.dvd_of_addOrderOf_dvd_of_forall_nsmul_ne_zero {M : Type*} [AddMonoid M] {c : M}
    {n i : ℕ} (h_ord : addOrderOf c ∣ i)
    (h : ∀ l : ℕ, l.Prime → l ∣ n → ¬∃ a : ℕ, l.Coprime a ∧ a • n • c = 0) :
    n ∣ i := by
  -- Otherwise `n = b g` and `i = a g` with `a`, `b` coprime and `b ≠ 1`; take a prime factor `l` of
  -- `b`. Then `a` is prime to `l`, and `a • n • c = (a b g) • c = b • (i • c) = 0`.
  obtain ⟨b, a, h_coprime, hn_eq, hi_eq⟩ := n.exists_coprime i
  by_contra h_not
  have hb_ne_one : b ≠ 1 := fun h_one ↦ h_not (hn_eq.dvd.trans (by simp [h_one, Nat.gcd_dvd_right]))
  obtain ⟨l, hl, hlb⟩ := exists_prime_and_dvd hb_ne_one
  refine h l hl (hlb.trans ⟨_, hn_eq⟩) ⟨a, h_coprime.of_dvd_left hlb, ?_⟩
  rw [smul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  exact h_ord.trans (hi_eq.dvd.trans (mul_dvd_mul_left a (Nat.gcd_dvd_left n i)))

/-- `Ω` is an algebraic closure of `ℚ`, on which `Γ` acts as the Galois group of `Ω/K`.
If the symbols `(ξ, x)` and `(χ, y)` are equal in `H²(Γ, Ωˣ)`, then `ξ` at the local Artin
symbol of `x` equals `χ` at that of `y`, at every place `v`: both are minus the local invariant of
the symbol, and the local invariant map is injective. -/
lemma abelianLift_artinAt_eq_of_cyclicClass_eq {ξ χ : QZChar Γ} {x y : Kˣ}
    (h_eq : cyclicClass (unitsModule Γ).ρ ξ (DiscreteUnits.ofBase Γ Ω (.ofMul x)) =
      cyclicClass (unitsModule Γ).ρ χ (DiscreteUnits.ofBase Γ Ω (.ofMul y)))
    (v : FinPlace K) :
    abelianLift ξ (artinAt Γ v (ideleAt v (principalIdele x))) =
      abelianLift χ (artinAt Γ v (ideleAt v (principalIdele y))) := by
  -- The value of a character at a local symbol is minus the local invariant of the symbol.
  have h_inv (ψ : QZChar Γ) (z : Kˣ) :
      classOfInvariant (decompGroup Γ (placeOver v))
          (fixedFieldOf (K := K) (decompGroup Γ (placeOver v))) (placeOver v)
          (abelianLift ψ (artinAt Γ v (ideleAt v (principalIdele z)))).toAdd =
        -(unitsModule Γ).resH2 (decompGroup Γ (placeOver v))
          (cyclicClass (unitsModule Γ).ρ ψ (DiscreteUnits.ofBase Γ Ω (.ofMul z))) :=
    v.isPlaceOver_placeOver.abelianLift_artinAt_principal (Γ := Γ) ψ z
  apply Multiplicative.toAdd.injective
  apply (v.isPlaceOver_placeOver.isLocalGalois_and_residueCard_eq_and_isUniformiser
    Γ).left.isClassOfInvariant_classOfInvariant.left
  rw [h_inv, h_inv, h_eq]

/-- The characters `χ : Γ → ℚ/ℤ` that satisfy the reciprocity law over `K`: `χ` kills the Artin
symbol of the finite idele of every `y ∈ Kˣ`. -/
noncomputable def reciprocityChars (K : Type) [Field K] [EmbeddedNumberField K]
    [IsProGalois Γ K Ω] : AddSubgroup (QZChar Γ) :=
  ⨅ y : Kˣ, AddMonoidHom.ker
    (.mk' (fun χ : QZChar Γ ↦ (abelianLift χ (artinMap Γ (principalIdele y))).toAdd)
      fun χ ψ ↦ by simp [abelianLift_add_eq_mul])

/-- For `g : Γ` and `n l : ℕ`, the characters `χ` for which `n • χ g` has order prime to `l`: some
`a` prime to `l` has `a • n • χ g = 0`. -/
noncomputable def QZChar.coprimeOrderSubgroup (g : Γ) (n l : ℕ) : AddSubgroup (QZChar Γ) :=
  let primeToL : Submonoid ℕ :=
    { carrier := l.Coprime, mul_mem' := .mul_right, one_mem' := l.gcd_one_right }
  (Submodule.torsion' ℤ QZ primeToL).toAddSubgroup.comap
    (.mk' (fun χ : QZChar Γ ↦ n • χ.val g) (by simp))

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.FockDualPair
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The raising operators of the Fock model for the signs `η` commute: `raiseOp η a` is
multiplication by `X a` if `η a = 1` and `-∂ a` otherwise. -/
theorem Fock.raiseOp_comm (η : R → ℤˣ) (a b : R) (P : MvPolynomial R ℂ) :
    raiseOp η a (raiseOp η b P) = raiseOp η b (raiseOp η a P) := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  -- For `a ≠ b`, each of `X a`, `∂ a` commutes with each of `X b`, `∂ b`.
  by_cases ha : η a = 1 <;> by_cases hb : η b = 1 <;>
    simp [raiseOp, ha, hb, hab, hab.symm, mul_left_comm, pderiv_comm a]

/-- The lowering operators of the Fock model for the signs `η` commute: `lowerOp η a` is `∂ a` if
`η a = 1` and multiplication by `X a` otherwise. -/
theorem Fock.lowerOp_comm (η : R → ℤˣ) (a b : R) (P : MvPolynomial R ℂ) :
    lowerOp η a (lowerOp η b P) = lowerOp η b (lowerOp η a P) := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  -- For `a ≠ b`, each of `X a`, `∂ a` commutes with each of `X b`, `∂ b`.
  by_cases ha : η a = 1 <;> by_cases hb : η b = 1 <;>
    simp [lowerOp, ha, hb, hab, hab.symm, mul_left_comm, pderiv_comm a]

/-- The commutator of the lowering operator `lowerOp η a` (`∂ a` or `X a`, by the sign `η a`) with
the raising operator `raiseOp η b` (`X b` or `-∂ b`) is the identity if `a = b`, and zero if not. -/
theorem Fock.lowerOp_raiseOp (η : R → ℤˣ) (a b : R) (P : MvPolynomial R ℂ) :
    lowerOp η a (raiseOp η b P) = raiseOp η b (lowerOp η a P) + if a = b then P else 0 := by
  rcases eq_or_ne a b with rfl | hab
  · -- This is Leibniz's rule `∂ (X * P) = X * ∂ P + P`, whatever the sign of `a`.
    by_cases ha : η a = 1 <;> simp [raiseOp, lowerOp, ha, add_comm]
  -- Operators in different variables commute.
  by_cases ha : η a = 1 <;> by_cases hb : η b = 1 <;>
    simp [raiseOp, lowerOp, ha, hb, hab, hab.symm, mul_left_comm, pderiv_comm a]

/-! ### Dual pair data and signs of the variables -/

variable [Fintype R]

variable {ε : R → ℤˣ} {ε' : C → ℤˣ} (T : FockDualPair ε ε' ι) (l : HCParam ε) (l' : HCParam ε')
  (Φ : MvPolynomial ι ℂ)

namespace FockDualPair

/-- The data with rows and columns exchanged: the sign `-σ`, the integers `γ'` and `γ` in this
order, and the variable of `(c, r)` named as that of `(r, c)`. -/
abbrev swap : FockDualPair ε' ε ι where
  globalSign := -T.globalSign
  rowShift := T.columnShift
  columnShift := T.rowShift
  varEquiv := (Equiv.prodComm C R).trans T.varEquiv

/-! ### Vacuum weight, the row action, Laplacians and polarisation -/

/-- The weight of the vacuum (the constant polynomial `1`) at a row of sign `s` for the action
`New.FockDualPair.oscRows`: `γ` minus the number of columns `c` with `σ * s * ε' c ≠ 1`. Each such
column contributes `-∂ (X * 1) = -1` to `E r r 1`. -/
def vacuumWeight (s : ℤˣ) : ℤ := T.rowShift - #{c : C | T.globalSign * s * ε' c ≠ 1}

/-- The entry in row `r` of the lowest `K`-type for `l = 2λ`, minus the weight of the vacuum on a
row of sign `ε r`. -/
abbrev relWeight (r : R) : ℤ := l.lowestKType r - T.vacuumWeight (ε r)

section

omit [Fintype ι]

/-- The operators `glOp η i j = raiseOp η i * lowerOp η j` satisfy the commutation rule
`[E i j, E k m] = δ_jk E i m - δ_im E k j` of the matrix units. Here `raiseOp η i` and `lowerOp η i`
are `X i` and `∂ i` if the sign `η i` is `1`, and `-∂ i` and `X i` otherwise. -/
theorem _root_.GRHReadable.New.Fock.glOp_commutator [DecidableEq ι] (η : ι → ℤˣ) (i j k m : ι) :
    glOp η i j * glOp η k m - glOp η k m * glOp η i j =
      (if j = k then glOp η i m else 0) - if i = m then glOp η k j else 0 := by
  refine LinearMap.ext fun P ↦ ?_
  -- Move the raising operators to the left; the terms of degree four then cancel.
  have h_order (p q r s : ι) : glOp η p q (glOp η r s P) =
      raiseOp η p (raiseOp η r (lowerOp η q (lowerOp η s P))) +
        if q = r then glOp η p s P else 0 := by
    simp [glOp, lowerOp_raiseOp, apply_ite (raiseOp η p)]
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h_order, h_order,
    raiseOp_comm η i k, lowerOp_comm η j m, add_sub_add_left_eq_sub]
  simp [DFunLike.ite_apply, eq_comm]

/-- Reversing all signs exchanges raising and lowering operators up to sign, so
`glOp (-η) i j = raiseOp (-η) i * lowerOp (-η) j` is `∓ lowerOp η i * raiseOp η j`, with the minus
sign when `η i = η j`. Here `raiseOp η i` and `lowerOp η i` are `X i` and `∂ i` if `η i = 1`, and
`-∂ i` and `X i` otherwise. -/
theorem _root_.GRHReadable.New.Fock.glOp_neg (η : ι → ℤˣ) (i j : ι) :
    glOp (-η) i j = (if η i = η j then -1 else 1 : ℂ) • (lowerOp η i * raiseOp η j) := by
  -- In each of the four cases of signs both sides are the same product of `X` and `∂`.
  rcases Int.units_eq_one_or (η i) with hi | hi <;>
    rcases Int.units_eq_one_or (η j) with hj | hj <;>
    simp [raiseOp, lowerOp, hi, hj, glOp]

/-- The operator by which the matrix unit `E a b` of `gl R` acts on the rows of the variables
`varEquiv (r, c)`: it is `s • ∑ c, glOp η (varEquiv (a, c)) (varEquiv (b, c)) + γ δ_ab`, where
`s = 1` if `ε a = ε b` and `s = σ` otherwise. -/
def oscRowsUnit (a b : R) : Module.End ℂ (MvPolynomial ι ℂ) :=
  (if ε a = ε b then 1 else T.globalSign : ℂ) •
      ∑ c : C, glOp T.indexSign (T.varEquiv (a, c)) (T.varEquiv (b, c)) +
    if a = b then ↑T.rowShift else 0

omit [Fintype R] in
/-- The sums over the columns `x` of the operators `glOp` between the variables `(a, x)` and
`(b, x)` satisfy the commutation rule of the matrix units `E a b` of `gl R`. Here `T.varEquiv` names
the variables, `T.indexSign` gives their signs, and `glOp η i j` raises in `i` after lowering in
`j`. -/
theorem sum_glOp_commutator (a b c d : R) :
    (∑ x : C, glOp T.indexSign (T.varEquiv (a, x)) (T.varEquiv (b, x))) *
          ∑ x : C, glOp T.indexSign (T.varEquiv (c, x)) (T.varEquiv (d, x)) -
        (∑ x : C, glOp T.indexSign (T.varEquiv (c, x)) (T.varEquiv (d, x))) *
          ∑ x : C, glOp T.indexSign (T.varEquiv (a, x)) (T.varEquiv (b, x)) =
      (if b = c then ∑ x : C, glOp T.indexSign (T.varEquiv (a, x)) (T.varEquiv (d, x)) else 0) -
        if a = d then ∑ x : C, glOp T.indexSign (T.varEquiv (c, x)) (T.varEquiv (b, x)) else 0 := by
  classical
  rw [Fintype.sum_mul_sum, Fintype.sum_mul_sum, sum_comm]
  simp only [← sum_sub_distrib, glOp_commutator]
  -- Only the pairs of equal columns contribute.
  simp [ite_and]

end

/-- For a sign `σ`, the factor that is `1` if `s = t` and `σ` if not is multiplicative along three
signs `s`, `t`, `u`. -/
theorem _root_.GRHReadable.New.ite_units_eq_mul_ite_units_eq (σ s t u : ℤˣ) :
    (if s = t then 1 else σ : ℂ) * (if t = u then 1 else σ : ℂ) =
      (if s = u then 1 else σ : ℂ) := by
  -- There are only two signs, so this is a check of cases.
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or t with rfl | rfl <;> rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp

omit [Fintype R] [Fintype ι] in
/-- The operators `oscRowsUnit a b`, by which the matrix units of `gl R` act on the rows, satisfy
the commutation rule `[E a b, E c d] = δ_bc E a d - δ_ad E c b`. -/
theorem oscRowsUnit_commutator (a b c d : R) :
    T.oscRowsUnit a b * T.oscRowsUnit c d - T.oscRowsUnit c d * T.oscRowsUnit a b =
      (if b = c then T.oscRowsUnit a d else 0) - if a = d then T.oscRowsUnit c b else 0 := by
  -- The sums over the columns satisfy the rule, the signs multiply as the rule needs, and the
  -- scalar terms are central.
  let sign (p q : R) : ℂ := if ε p = ε q then 1 else T.globalSign
  let rowSum (p q : R) : Module.End ℂ (MvPolynomial ι ℂ) :=
    ∑ x : C, glOp T.indexSign (T.varEquiv (p, x)) (T.varEquiv (q, x))
  have h_unit (p q : R) :
      T.oscRowsUnit p q = sign p q • rowSum p q + (if p = q then (T.rowShift : ℂ) else 0) • 1 := by
    simp [oscRowsUnit, sign, rowSum, Int.cast_smul_eq_zsmul]
  have h_sign_self (p : R) : sign p p = 1 := ite_eq_left rfl
  have h_sign (p q r : R) : sign p q * sign q r = sign p r :=
    ite_units_eq_mul_ite_units_eq T.globalSign (ε p) (ε q) (ε r)
  have h_central : T.oscRowsUnit a b * T.oscRowsUnit c d - T.oscRowsUnit c d * T.oscRowsUnit a b =
      (sign a b * sign c d) • (rowSum a b * rowSum c d - rowSum c d * rowSum a b) := by
    simp only [h_unit, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [h_central, T.sum_glOp_commutator, h_unit, h_unit]
  by_cases hbc : b = c <;> by_cases had : a = d <;>
    simp [rowSum, hbc, had, h_sign, h_sign_self, smul_sub, eq_comm, mul_comm (sign d b)]

/-- The commutation rule `[x E a b, y E c d] = x y (δ_bc E a d - δ_ad E c b)` for multiples of two
matrix units in `Matrix R R ℂ`. -/
theorem _root_.GRHReadable.New.single_mul_single_sub_single_mul_single (a b c d : R) (x y : ℂ) :
    Matrix.single a b x * Matrix.single c d y - Matrix.single c d y * Matrix.single a b x =
      (if b = c then Matrix.single a d (x * y) else 0) -
        if a = d then Matrix.single c b (x * y) else 0 := by
  by_cases hbc : b = c <;> by_cases had : a = d <;>
    simp [hbc, had, Ne.symm, mul_comm y x]

/-- The oscillator action of `gl R` on the rows of the variables `varEquiv (r, c)`: the linear
map that sends the matrix unit `E a b` to `oscRowsUnit a b`. For `σ = -1` its noncompact part
changes sign. -/
def oscRows : GlModule R (MvPolynomial ι ℂ) where
  ρ := liftLinear ℂ fun a b : R ↦ LinearMap.id.smulRight (T.oscRowsUnit a b)
  map_bracket X Y := by
    -- Both sides are additive in `X` and in `Y`, so it suffices to treat multiples of matrix units.
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add X X' hX hX' => simp only [add_mul, mul_add, map_add, add_sub_add_comm, hX, hX']
    | h_std_basis a b x =>
      induction Y using Matrix.induction_on' with
      | h_zero => simp
      | h_add Y Y' hY hY' => simp only [add_mul, mul_add, map_add, add_sub_add_comm, hY, hY']
      | h_std_basis c d y =>
        have h_commutator :
            (x • T.oscRowsUnit a b) * (y • T.oscRowsUnit c d) -
                (y • T.oscRowsUnit c d) * (x • T.oscRowsUnit a b) =
              (if b = c then (x * y) • T.oscRowsUnit a d else 0) -
                if a = d then (x * y) • T.oscRowsUnit c b else 0 := by
          rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm y x, ← smul_sub,
            oscRowsUnit_commutator, smul_sub, smul_ite_zero, smul_ite_zero]
        rw [single_mul_single_sub_single_mul_single, map_sub, apply_ite (liftLinear ℂ _),
          apply_ite (liftLinear ℂ _)]
        simpa using h_commutator.symm

section

omit [Fintype ι]

theorem oscRows_E (a b : R) : T.oscRows.E a b = T.oscRowsUnit a b := by
  simp [oscRows, E]

/-- The operator `∑ c, glOp (a, c) (b, c)` over the columns `c` where `(a, c)` has sign `-1`. For
`ε a ≠ ε b` it is the Laplacian `-∑ c, ∂_{a c} ∂_{b c}`: up to the factor `σ`, the part of the
matrix unit `E a b` of `New.FockDualPair.oscRows` that lowers the degree. -/
def fockLaplacian (a b : R) : Module.End ℂ (MvPolynomial ι ℂ) :=
  ∑ c : C with T.varSign (a, c) = -1, glOp T.indexSign (T.varEquiv (a, c)) (T.varEquiv (b, c))

/-- The polarisation `∑ c, X_{a c} * ∂Φ/∂X_{b c}` of the polynomial `Φ`, summed over the columns `c`
where the variable `(b, c)` has sign `s`. -/
def polarisation (a b : R) (s : ℤˣ) : MvPolynomial ι ℂ :=
  ∑ c : C with T.varSign (b, c) = s, X (T.varEquiv (a, c)) * _root_.MvPolynomial.pderiv (T.varEquiv (b, c)) Φ

/-! ### Matching parameters and joint harmonics -/

/-- The row `r` is matched with the column `c`: with `n = card R`, `n' = card C` and
`a = l r - 2γ + n'`, one has `a = -(l' c - 2γ' + n)` and `|n - n'| < σ * ε r * ε' c * a`. -/
abbrev IsMatchedPair (r : R) (c : C) : Prop :=
  T.centredParam l r = -T.swap.centredParam l' c ∧
    |(Fintype.card R - Fintype.card C : ℤ)| < T.varSign (r, c) * T.centredParam l r

/-- `∂_{a c} ∂_{b c} Φ = 0` whenever `ε a ≠ ε b`. This says that no monomial of `Φ` contains two
variables of one column `c` from rows of opposite signs. -/
def IsTermwiseHarmonic : Prop :=
  ∀ (a b : R) (c : C), ε a ≠ ε b → _root_.MvPolynomial.pderiv (T.varEquiv (a, c)) (_root_.MvPolynomial.pderiv (T.varEquiv (b, c)) Φ) = 0

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem swap_indexSign : T.swap.indexSign = -T.indexSign := by
  ext i
  simp [pairSign, mul_right_comm T.globalSign]

/-- For a dual pair `T` in Fock space, with sign `σ`, integers `γ` and `γ'`, and variables
`varEquiv (r, c)` indexed by rows `r : R` and columns `c : C`, the matrix unit `E a b` of `gl C`
acts on the columns by `s • (-∑ r, lowerOp η (varEquiv (r, a)) * raiseOp η (varEquiv (r, b))) + γ'
δ_ab`, where `s = 1` if `ε' a = ε' b` and `s = σ` otherwise. This column action is `T.swap.oscRows`,
the row action of the swapped pair, whose sign is `-σ`. Here `η` gives the signs of the variables,
`raiseOp η i` and `lowerOp η i` are `X i` and `∂ i` if `η i = 1` and `-∂ i` and `X i` otherwise, and
the integer `γ'` of the pair acts as a scalar. -/
theorem swap_oscRows_E (a b : C) :
    T.swap.oscRows.E a b =
      (if ε' a = ε' b then 1 else T.globalSign : ℂ) •
          -∑ r : R, lowerOp T.indexSign (T.varEquiv (r, a)) * raiseOp T.indexSign
            (T.varEquiv (r, b)) +
        if a = b then ↑T.columnShift else 0 := by
  -- Two variables of one row have equal signs exactly when their columns do; `glOp_neg` then
  -- gives each term of the sum.
  have h_sign (r : R) : T.indexSign (T.varEquiv (r, a)) = T.indexSign (T.varEquiv (r, b)) ↔ ε' a =
    ε' b := by
    simp [pairSign]
  have h_sum : ∑ r : R, glOp T.swap.indexSign (T.swap.varEquiv (a, r)) (T.swap.varEquiv (b, r)) =
      (if ε' a = ε' b then -1 else 1 : ℂ) •
        ∑ r : R, lowerOp T.indexSign (T.varEquiv (r, a)) * raiseOp T.indexSign
          (T.varEquiv (r, b)) := by
    simp only [swap_indexSign, glOp_neg, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      h_sign, smul_sum]
  rw [oscRows_E, oscRowsUnit, h_sum]
  by_cases hab : ε' a = ε' b <;> simp [hab]

end

end FockDualPair

export FockDualPair (vacuumWeight oscRowsUnit oscRows oscRows_E fockLaplacian polarisation
  IsMatchedPair IsTermwiseHarmonic swap_oscRows_E)

end OscillatorDefs

/-!
## Swap symmetry, Laplacians and Fischer decomposition in Fock space

On polynomials `⟪P, Q⟫` is the Fischer inner product `fockPairing (conj P) Q`, for which `X i` is
adjoint to `∂_i`. For it, `New.Fischer.perpInDegree j G` is the orthogonal complement of `G` in
degree at most `j`.

* `New.Fischer.oscRows_E_eq_polarisation_sub`: the compact matrix units, expressed by polarisations
  and the vacuum weight `New.FockDualPair.vacuumWeight`.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.FockJointHarmonics
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.Fischer end GRHReadable.New.Fischer
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.FockDualPair end GRHReadable.New.FockDualPair
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weights of matched pairs and uniqueness of joint harmonics in Fock space

This file studies the weights of matched pairs of the parameters `l` and `l'` of a dual pair
`T : New.FockDualPair`. It proves that the joint harmonic is unique up to a scalar, and that one of
its two weights suffices for this. Here `New.FockDualPair.IsMatchedPair` says that row `r` is
matched with column `c`.

The proof of uniqueness has three steps.
* The weights relative to the vacuum: `New.IsMatch.relWeight_eq_neg`,
  `New.IsMatch.sign_mul_relWeight_nonneg`.
* Both polarisations in a raising operator kill a highest harmonic polynomial, and a row has
  variables of one sign: `New.DiscreteSeries.polarisation_eq_zero_of_isCompactPrimitive`,
  `New.DiscreteSeries.polarisation_self_eq_smul_of_isCompactPrimitive`.
* Such a polynomial does not vanish at the 0-1 matrix of the matching:
  `New.IsMatch.eval_matchingPoint_ne_zero`.

## Main definitions and results

* `New.IsMatch.unique`, `New.IsJointHarmonic.exists_eq_smul_of_row_weight`,
  `New.IsJointHarmonic.exists_eq_smul_of_column_weight`: the joint harmonic is unique up to a
  scalar, and one of its two weights suffices for this.
* `New.IsMatch.eval_matchingPoint_ne_zero`: a pre-joint harmonic does not vanish at the point
  `New.FockDualPair.matchingPoint`, the 0-1 matrix of the matching.

Notions from other files:
* `New.HCParam.HasGap`: `l.HasGap h` says that the entries of `l = 2λ` are distinct and congruent to
  `n − 1` mod 2, where `n` is their number, and `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.IsKHighest`: `x` is a `K`-highest vector of weight `ν`: each `E a a` acts on it by
  `ν a`, and it is killed by the compact raising operators, the `E a b` with `ε a = ε b` and
  `l b < l a`. The second condition alone is `New.GlModule.IsCompactPrimitive`.
* `New.HCParam.lowestKType`: for a parameter `l = 2λ`, the integer vector `λ + ρ − 2ρ_c`, which is
  the highest weight of the lowest `K`-type.
* `New.FockDualPair.IsPreJointHarmonic`: `Φ ≠ 0` is killed by the compact raising operators of the
  columns and by the Laplacians of both sides, and is `K`-highest of weight `l.lowestKType` for
  rows.
* `New.FockDualPair.relWeight`: the entry in row `r` of the lowest `K`-type for `l`, minus the
  weight of the vacuum on a row of sign `ε r`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Theta.LocalCorrespondence` for sources.
-/

noncomputable section

section JointHarmonicUnique

open _root_.Fintype (card)

namespace New

variable {R C ι : Type} [Fintype R] [Fintype C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {l : HCParam ε} {l' : HCParam ε'} {T : FockDualPair ε ε' ι}

@[local grind .] theorem DiscreteSeries.int_unit_val_eq_one_or_neg_one (x : ℤˣ) :
    (x : ℤ) = 1 ∨ (x : ℤ) = -1 :=
  Int.isUnit_iff.1 x.isUnit

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.InnerProductSpace _root_.ComplexOrder _root_.GRHReadable.New.Fischer _root_.GRHReadable.New.Fock _root_.Int _root_.Finset.Int _root_.Units _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.FockDualPair

/-! ### The weights of rows and columns relative to the vacuum -/

/-- Let `l` be a parameter with a gap (only distinctness and parity of its entries matter). Twice
`T.relWeight l r`, the entry of the lowest `K`-type minus the weight of the vacuum in row `r`, is
`l r + ∑ j, ε r * ε j * sign (l j - l r) - 2γ + card C - ∑ c, η (r, c)`, where `γ` is the constant
of the row action and `η (r, c)` the sign of the variable `(r, c)`. -/
@[local grind .] theorem HCParam.HasGap.two_mul_relWeight {h : ℕ} (r : R) (hg : l.HasGap h) :
    2 * T.relWeight l r = l r + ∑ j : R, ε r * ε j * (l j - l r).sign -
      (2 * T.rowShift - (card C - ∑ c : C, (T.varSign (r, c) : ℤ))) := by
  have rows : twoRho l (fun a b : R ↦ ε a ≠ ε b) r - twoRho l (fun a b : R ↦ ε a = ε b) r =
      ∑ j : R, ε r * ε j * (l j - l r).sign := by
    push_cast [twoRho, card_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [ne_eq, Units.ext_iff]
    grind
  have cols : (2 * #{c : C | T.globalSign * ε r * ε' c ≠ 1} : ℤ) =
      card C - ∑ c : C, (T.varSign (r, c) : ℤ) := by
    push_cast [Fintype.card_eq_sum_ones, card_filter, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    obtain h_sign | h_sign := units_eq_one_or (T.globalSign * ε r * ε' c) <;>
      simp [pairSign, h_sign]
  rw [relWeight, mul_sub, two_mul_lowestKType hg, vacuumWeight, ← rows, ← cols]
  ring

/-! ### Highest harmonic polynomials

A compact raising operator `E a b` is the difference of two polarisations. -/

/-! ### The value at the matrix of the matching -/

end New

end JointHarmonicUnique

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.CoefficientRings
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraAinfWittCFlat _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAlgebraPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instAlgebraWittVector_solutions _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharPResidueFieldOFlat _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFaithfulSMulPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteAinfSpanInsertSetSingletonXi _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgClosedCFlat _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instMulSemiringActionCFlat _root_.GRHReadable.New.Period.instPerfectRingMultiplicativeOfModuleNNRat_solutions _root_.GRHReadable.New.Period.instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf _root_.GRHReadable.New.Period.instSMulCommClassPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpOfFrobGal _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}

/-- The action of ℤ_ℓ on ℚ̄_ℓ is continuous, ℤ_ℓ being the unit ball `PadicInt.subring ℓ` of ℚ_ℓ. -/
instance instContinuousSMulPadicIntPadicAlgCl_solutions : ContinuousSMul ℤ_[ℓ] (PadicAlgCl ℓ) := (subring ℓ).continuousSMul (PadicAlgCl ℓ)

end New
end GRHReadable
end


