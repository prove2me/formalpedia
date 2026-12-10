-- Prove2me | Definitions.hex_76.hex_60.Def_GRHReadableT114
-- name    : GRHReadableT114
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:34:47.593527+00:00
-- url     : https://prove2.me/theorems/7660d2c6-3914-524a-a8bf-846c405d8403
-- title:
--   Definitions bundle GRHReadableT114 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 80 declarations of that development: 12 definitions, 1 inductive type or structure and 67 theorems. The definitions and types are `GRHReadable.New.Grading.besselRow`, `GRHReadable.New.Grading.powerCoeff`, `GRHReadable.New.Grading.stringMapFin`, `GRHReadable.New.Grading.stringPower`, `GRHReadable.New.Grading.stringSum`, `GRHReadable.New.IsDualPairing`, `GRHReadable.New.Space.IsThetaLift`, `GRHReadable.New.Space.Splitting.homTarget`, `GRHReadable.New.Space.homAtPoint`, `GRHReadable.New.Space.homBicharacter`, `GRHReadable.New.Space.homHeisenbergOp`, `GRHReadable.New.Space.twistedPairWeil`, `GRHReadable.New.degreeZeroPart`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`, `Lib.ClassField.HeckeCharacter.SplitTameCharacters`, `Lib.GLn.Dual`, `Lib.SiegelWeil.SingularForms.CentreCoefficients`, `Lib.Weil.DualPair.FiniteAction`, `Lib.Weil.DualPair.KernelDecay`, `Lib.Weil.DualPair.MixedModel`, `Lib.Weil.DualPair.WeilAction`, `Lib.Weil.Periods.BesselIntegral`, `Lib.Weil.Periods.GradedLattice`, `Lib.Weil.Periods.Grading`, `Lib.Weil.Periods.PointLattice`, `Lib.Weil.Periods.StringPowers`, `New.Spanning.Unfolding.BesselLevelStructure`, `New.UpperBound.Seesaw.IntegralAsCosetSum`.
--
--   **Imports.** It imports the bundles `GRHReadableT091`, `GRHReadableT092`, `GRHReadableT094`, `GRHReadableT095` and `GRHReadableT097` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT133`, `GRHReadableT134`, `GRHReadableT135` and `GRHReadableT137`; the proofs of `GRHReadable.New.Filling.IsFillingData.cosetAmplitude_eq_kloostermanSum_smul` and `GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_d2.hex_a0.Def_GRHReadableT091
import Definitions.hex_32.hex_2a.Def_GRHReadableT092
import Definitions.hex_73.hex_3b.Def_GRHReadableT094
import Definitions.hex_7f.hex_1e.Def_GRHReadableT095
import Definitions.hex_f1.hex_ac.Def_GRHReadableT097

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.formalDegree_pos _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic forms on definite unitary groups, their pairing and Harish-Chandra parameters

This file studies forms on the definite unitary group of a hermitian space. A weight `(κ, e)`
records, at each infinite place `τ`, the number `κ τ h` of columns of height `h` of a Young diagram
and the power `e τ` of the determinant.

## Main definitions and results

* `New.AlgForm`: functions `φ` on the finite adelic points `New.Gf` with `φ(γ g) = ρ(γ) φ(g)` for
  rational `γ`, where `ρ = New.Space.weightRep`, whose stabiliser under right translation is open;
  `New.algFormRep` is right translation.
* `New.algFormCoeff`, `New.ofAlgForm`: from a form `φ` to the function `(x, g) ↦ L (ρ(x⁻¹) φ(g))`,
  `ρ = New.conjWeylRep`, for any linear form `L` and for the pairing with `New.highestVector`.
* `New.smoothPairing`, `New.smoothPairing_formTranslation`: a pairing B of coefficient vectors
  invariant under `New.Space.weightRep` gives a pairing of forms, by integration over Γ\G_f,
  invariant under G_f.
* `New.IsHCParam.eq_hcParameter`, `New.IsHCParam.exists_decreasingPosition_eq`: the entries of a
  parameter `l` are those of `New.hcParameter`, in the decreasing order of `l`;
  `New.IsHCParam.lowestKType_eq`: the highest weight that `l` determines.
* `New.highestVector_cyclic`: for injective `l w` and signs all 1, the highest vector
  `New.highestVector` of `New.conjWeylRep` is cyclic (`New.span_translate_highestVector_eq_top`),
  and so is its dual (`New.span_gramForm_highestVector_comp_eq_top`).
* `New.IsHCParam.prod_formalDegree`: the product of the formal degrees `New.HCParam.formalDegree` is
  the dimension.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.embFin`: For a space (J, x), the homomorphism U(J)(E) → G_f sending γ to the finite
  part of x^{-1} γ x.
* `New.conjWeylRep`: The complex linear representation of weight (κ, e) of the product over places
  of the unitary groups of signs s, acting by the matrices `New.conjWeylMatrix`.
* `New.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order: at each place `w` the numbers `l w i` are distinct, and each of them is
  `hcParameter κ e (card n) w p` for some position `p < card n`.
* `New.HCParam.dsCoeff`: The function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block
  diagonal part of g and Ξ the normalised integral `New.HCParam.flenstedJensen`.

## Relation to the literature

Known result: algebraic modular forms on definite unitary groups, their invariant pairing and
Harish-Chandra parameters. Source: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999).
-/

noncomputable section

/-!
## Harish-Chandra parameters, formal degrees and dimension

Facts on `New.IsHCParam κ e l`: the vector `l` lists, at each place and in some order, twice the
Harish-Chandra parameter `λ + ρ` of the weight `(κ, e)` of the compact group `U(n)`.
`New.hcParameter` is that vector as a decreasing sequence, and `New.decreasingPosition` is the
position of an index in it.
-/

section WeightParameter

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

variable {Φ n : Type} [Fintype Φ] [Fintype n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {N : ℕ} {l : Φ → HCParam (n := n) 1}

/-! ### Existence of parameters, and cyclicity of the highest vector -/

variable [DecidableEq Φ]

/-- Let each `l w` be injective, v⁺ = `New.highestVector`, ρ = `New.conjWeylRep` and
⟨·,·⟩ = `New.gramForm`. If f(ρ(x) v⁺) ⟨v⁺, ρ(x⁻¹) u⟩ = 0 for all x in the compact group (`USign 1`
at each place), then f(u) = 0. -/
lemma apply_eq_zero_of_mul_gramForm_highestVector [DecidableEq n]
    (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ)
    (f : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) (u : WeylIndex n κ → ℂ)
    (h_zero : ∀ x : Φ → USign 1, f (conjWeylRep κ e (s := 1) x (highestVector κ l)) *
      gramForm (highestVector κ l) (conjWeylRep κ e (s := 1) x⁻¹ u) = 0) :
    f u = 0 := by
  -- The highest vector is a unit vector, so by Schur orthogonality the mean of the product is
  -- `(dim ρ)⁻¹ f u`.
  have h_schur : ∫ x : Φ → USign 1, f (conjWeylRep κ e (s := 1) x (highestVector κ l)) *
      gramForm (highestVector κ l) (conjWeylRep κ e (s := 1) x⁻¹ u) =
        (card (WeylIndex n κ) : ℂ)⁻¹ * f u := by
    rw [schur_orthogonality, gramForm_highestVector_self hl, mul_one]
  simp only [h_zero, integral_zero] at h_schur
  exact (mul_eq_zero_iff_left (inv_ne_zero (Nat.cast_ne_zero.2 card_ne_zero))).1 h_schur.symm

/-- Let each `l w` be injective, so that it orders the indices and gives the vector
`v⁺ = New.highestVector κ l`. A vector `u` is zero if all its translates ρ(x)u are orthogonal to
v⁺ for the form `New.gramForm`. Here x runs over the compact group (`USign 1` at each place) and
ρ = `New.conjWeylRep` is its representation of weight (κ, e). -/
lemma eq_zero_of_forall_gramForm_translate_eq_zero [DecidableEq n]
    (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ) (u : WeylIndex n κ → ℂ)
    (h_orth : ∀ x : Φ → USign 1, gramForm (highestVector κ l) (conjWeylRep κ e (s := 1) x u) = 0) :
    u = 0 := by
  funext i
  exact apply_eq_zero_of_mul_gramForm_highestVector hl e (LinearMap.proj i) u (by simp [h_orth])

/-- Let each `l w` be injective, and let v⁺ = `New.highestVector κ l`. The linear forms
u ↦ ⟨v⁺, ρ(x)u⟩ span the dual space. Here ⟨·,·⟩ = `New.gramForm`, and x runs over the compact
group (`USign 1` at each place), acting in weight (κ, e) by ρ = `New.conjWeylRep`. -/
lemma span_gramForm_highestVector_comp_eq_top [DecidableEq n]
    (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ) :
    Submodule.span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦
      gramForm (highestVector κ l) ∘ₗ conjWeylRep κ e x) = ⊤ := by
  -- The common kernel of these forms is zero, so it lies in the kernel of every linear form `f`.
  refine Submodule.eq_top_iff'.2 fun f ↦
    FiniteDimensional.mem_span_of_iInf_ker_le_ker fun u hu ↦ ?_
  have h_orth (x : Φ → USign (1 : n → ℤˣ)) :
      gramForm (highestVector κ l) (conjWeylRep κ e x u) = 0 := (Submodule.mem_iInf _).1 hu x
  simp [eq_zero_of_forall_gramForm_translate_eq_zero hl e u h_orth]

/-! ### Positions in the decreasing order -/

/-! ### Consequences of `New.IsHCParam` -/

end New

end WeightParameter

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.SplitTameCharacters
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Splitting character on U(1), characters tamely ramified at split places, theta integrals

The subject is continuous characters of U(1)(𝔸), the norm-one adeles of a CM field E, with their
weights and tame parts (`New.AutChar.HasWeight`). Write x̄ for complex conjugation, w̄ for the place
conjugate to w, and υ for the splitting character of the Weil data (`New.WeilData`). The file first
computes the base change x ↦ μ(x / x̄) on local units. It then introduces characters tamely ramified
exactly at a set of split places, and defines the theta integral of a datum for an arbitrary pair
of characters.

## Main definitions and results

* `New.AutChar.HasWeight.baseChange_finPart_locIdele`: if μ has tame part ψ, w̄ ≠ w and ψ is trivial
  at w̄, the base change x ↦ μ(x / x̄) is given on local units at w by ψ_w.
* `New.AutChar.HasWeight.baseChange_finPart_locIdele_eq_one`: if w̄ = w and ψ_w is trivial, the
  base change is trivial on E_w^×.
* `New.WeilData.upsilonU1_hasWeight`, `New.WeilData.baseChange_upsilonU1`: on U(1), υ has weight 1
  and trivial tame part, and its base change is υ².
* `New.Exchange.SplitTameChar`: a character of positive weight, tamely ramified exactly on a
  nonempty set S of split places. `New.Exchange.SplitTameChar.semilocalChar` is its character at S.
* `New.Exchange.SplitTameChar.tameLocalChar`: the character at S is tame in the sense of
  `New.TameLocalChar`.
* `New.Exchange.thetaIntegral`: the integral over [U(T)] of the theta kernel of the dual pair
  (U(S), U(T)), for arbitrary characters a and b of U(1)(𝔸).

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.divStar`: The map x ↦ x / x̄ from ideles to norm-one adeles.

## Relation to the literature

The results of this file are known; see `Lib.ClassField.Global.CMSplittingCharacters` and
`Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-!
## Base change at local units and the splitting character on U(1)

`New.locIdele` places any element of E_w^× at w in the ideles, with 1 at all other places.
-/

/-!
## Characters tamely ramified at split places, local data and theta integrals

The theta integral is defined for an arbitrary pair of characters of U(1)(𝔸). For a character
tamely ramified at split places, its character at the ramified places is shown to be tame.
-/

namespace New.Exchange

open _root_.NumberField _root_.Pi _root_.GRHReadable.New.Space _root_.GRHReadable.New.SemilocalField _root_.IsLocalRing _root_.WithZero _root_.MulChar

variable (E : Type) [Field E] [CMType E] [WeilData E]
  {F n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} [SemilocalField F]
  (A : Set (FinPlace E)) (π : 𝔸f E →+* F) (S : Space E n s) (T : Space E n' s')
  (P : Finset (FinPlace E))

variable {E}

/-! ### Reading the components at a set of places -/

variable {μ : InfinitePlace E → ℤ} {P A π} (𝔠 : SplitTameChar E μ) (a b : AutChar E)
  (f : 𝒮 (S.hom T)) (v : Heisenberg.IsVacuum.Model
    (Fock.realHeisenberg (realSigns E (homSigns s s'))))
  (Ψ : _ → ℂ) (i : P)

omit [WeilData E]

lemma evalPlaces_mem_O : ∀ x ∈ Ô E, evalPlaces P x ∈ O :=
  fun _ hx ↦ mem_O_locProd.mpr fun i ↦ mem_Ô.mp hx i

/-! ### Units at the places of P -/

attribute [local simp] _root_.GRHReadable.New.Exchange.residueAt_eq_zero
/-- An element of ∏_{w∈P} E_w is an integral unit exactly when each component has valuation 1. -/
lemma isIntegralUnit_iff_v_eq_one {t : LocProd P} :
    IsIntegralUnit t ↔ ∀ i : P, Valued.v (t i) = 1 := by
  -- Integral means `v ≤ 1` at each place, a residue that is not zero means `1 ≤ v`.
  have h_unit_iff (ht : t ∈ O) : IsIntegralUnit t ↔ ∀ i : P, 1 ≤ Valued.v (t i) := by
    simpa only [ne_eq, residueAt_eq_zero, not_lt] using
      (isIntegralUnit_iff_isUnit (u := ⟨t, ht⟩)).trans isUnit_iff_residueAt_ne_zero
  constructor
  · rintro ⟨ht_O, ht_inv⟩ i
    exact le_antisymm (mem_O_locProd.mp ht_O i) ((h_unit_iff ht_O).mp ⟨ht_O, ht_inv⟩ i)
  · intro h_val
    exact (h_unit_iff (mem_O_locProd.mpr fun i ↦ (h_val i).le)).mpr fun i ↦ (h_val i).ge

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.Dual
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Duality of integral GL(n) representations, mixed weights and the Cartan product

The integral representations of `∏_τ GL(n_τ)` act on lattices with bases of products of minors, and
a weight `κ` counts the columns of each height. For the reversed weight `κ'_τ(h) = κ_τ(|n_τ| - h)`,
the representation of weight `κ` composed with `g ↦ g⁻¹ᵀ` is that of weight `κ'` twisted by a power
of the determinant, through a unimodular, isometric, equivariant integer matrix. With this matrix,
the representation of mixed weight with positive part `kp` and negative part `km` embeds integrally
into the tensor product of the representation of weight `kp` with that of weight `km` composed with
`g ↦ g⁻¹ᵀ`. For a splitting `ε : N ⊕ m ≃ n` of the letters, this embedding sends the Cartan product
of vectors of weights `kp` and `km` to their tensor, and the squared norm of the product is
multiplicative. Finally, the representations of `GL n` with parameters `l` and `-l` are paired
invariantly by an integer matrix.

## Main definitions and results

* `New.GL.exists_star_matrix`: the product of the Hodge stars of the columns, a signed bijection
  between basis tensors that replaces each column by its complement.
* `New.GL.exists_int_duality_matrix`: the integer matrix by which the star maps one Weyl module to
  the other.
* `New.GL.IsDualIsometry`, `New.exists_isDualIsometry`: this matrix is unimodular, isometric and
  equivariant; `New.exists_dual_isometry` states these properties as one conjunction.
* `New.GL.MixedCartanEmbedding`: the integer matrix of the embedding and the four properties asked
  of it; `New.GL.weylEvalAt` is the evaluation vector at the array `New.permArray` of a map of rows.
* `New.mixedWeight`: the weight with `kp τ i + km τ (card n - i)` columns of height `i`.
* `New.nonempty_mixedCartanEmbedding`, `New.mixedCartan`: such an embedding exists for this weight,
  and a chosen one.
* `New.Rows.cartanProduct`: the product; `New.Rows.mixedCartan_mulVec_cartanProduct`: `mixedCartan`
  sends it to the tensor of the factors.
* `New.exists_isDualPairing_of_isHCParam`: the pairing is invariant and computes `New.ofAlgForm` at
  `-l`. It is invertible up to the hook number. It is isometric for the Gram norms `New.weylNormSq`.

Notions from other files:
* `New.permArray`: For maps e_τ from rows to natural numbers, the array over R whose entry at row
  (τ,a), column i is 1 if e_τ(a)=i and 0 otherwise.
* `New.nablaFamily`: The module of Borel semi-invariant polynomials of weight `New.diagramWeight`,
  in which `New.nablaBasis` gives coordinates (`New.sum_coords_nablaBasis`).
* `New.weylRep`: The monoid homomorphism from ∏_τ GL(n_τ,R) to square matrices sending g to ∏_τ
  det(g_τ)^{e_τ} times the Schur matrix of g, for integers e_τ.
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.weylEval`: The vector of values of the basis minor products at an array y.

## Relation to the literature

Known result: Dual of a Weyl module by Jacobi's complementary minors, and the Cartan component. Here
the results are stated for products of GL_n. The duality and the Cartan map are given by integer
matrices that are isometric and equivariant over fields of characteristic 0. The duality has an
integral inverse and the Cartan map has an integral left inverse. Source: Fulton, Harris,
Representation Theory, 1991, section 15.5; Jantzen 2003; for Jacobi's identity, Grinberg, An
Introduction to Algebraic Combinatorics, Thm 6.4.48.
-/

/-!
## The Cartan product in the mixed Weyl module

A splitting `ε : N ⊕ m ≃ n` of the letters `n` gives a product of a vector of weight `kp` in the
letters `N` and a vector of weight `km` in the letters `m`, with values in the mixed weight.

* `New.Rows.HasColumnsBelow`: `card N ≤ card n`, and the weight has no column of height h with
  `card N ≤ h < card n`.
* `New.Rows.cartanProduct`: the product, moved by a tuple `g` of invertible matrices.
* `New.Rows.mixedCartan_mulVec_cartanProduct`: `New.mixedCartan` sends the product to the tensor
  product of the two factors.
-/

namespace New.Rows

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Kronecker _root_.Sum _root_.GRHReadable.New.«GL»

variable {Φ n N m R L : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype N] [Fintype m] {kp km : Φ → ℕ → ℕ} [NormedField L] [IsUltrametricDist L]

omit [Fintype n] in
/-- Casting an integer matrix product entrywise to `R` and applying it to `v` is applying the
casts of the two factors in turn. -/
lemma _root_.GRHReadable.New.map_intCast_mul_mulVec (A : Matrix n m ℤ) (B : Matrix m N ℤ) (v : N → R) :
    (A * B).map (↑) *ᵥ v = A.map (↑) *ᵥ B.map (↑) *ᵥ v := by
  simp [← Int.coe_castRingHom]

/-- Let `n × N` matrices act on the weight `kp` (`New.FitsRanks`: `card N ≤ card n` and `kp` has no
column of height strictly between the two). Over an ultrametric normed field, the Schur matrix
of such matrices with entries of norm at most `1` does not increase the sup norm. -/
lemma norm_schur_mulVec_le [DecidableEq n] [DecidableEq N]
    (hF : FitsRanks (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp)
    {A : Φ → Matrix n N L} (hA : ∀ (τ : Φ) (i : n) (j : N), ‖A τ i j‖ ≤ 1)
    (v : WeylIndex N kp → L) : ‖schur kp A *ᵥ v‖ ≤ ‖v‖ := by
  -- `A` comes from the valuation ring, hence so does its Schur matrix: its entries have norm `≤ 1`.
  let 𝒪 : Subring L := (NormedField.valuation (K := L)).integer
  let A₀ (τ : Φ) : Matrix n N 𝒪 := fun i j ↦ ⟨A τ i j, hA τ i j⟩
  have h_entry (i : WeylIndex n kp) (j : WeylIndex N kp) : ‖schur kp A i j‖ ≤ 1 := by
    rw [show schur kp A = (schur kp A₀).map 𝒪.subtype from schur_map hF A₀ 𝒪.subtype]
    exact (schur kp A₀ i j).prop
  exact (norm_mulVec_le h_entry v).trans_eq (one_mul ‖v‖)

end New.Rows

/-!
## The invariant integral pairing of opposite weights

`New.IsHCParam κ e l` says that `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`.
`New.ofAlgForm` passes from vector-valued algebraic forms to functions on the adelic group.
-/

section DualWeights

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

section Parameter

variable {Φ n : Type} [Fintype Φ] [Fintype n] {κ κ' : Φ → ℕ → ℕ} {e e' : Φ → ℤ} {l : Φ → n → ℤ}

/-- In rank `N`, for `p + 1 < N`, entries `p` and `p + 1` of the parameter `New.hcParameter`
differ by twice the number `κ w (p + 1)` of columns of height `p + 1`, plus two. -/
lemma hcParameter_sub_succ {N p : ℕ} (w : Φ) (hp : p + 1 < N) :
    hcParameter κ e N w p - hcParameter κ e N w (p + 1) = 2 * κ w (p + 1) + 2 := by
  classical
  have h_row : diagramWeight (fun _ ↦ N) κ (w, p) =
      diagramWeight (fun _ ↦ N) κ (w, p + 1) + κ w (p + 1) := by
    rw [GL.diagramWeight_eq_succ_add, ite_eq_left hp]
  simp only [hcParameter, h_row]
  push_cast
  ring

end Parameter

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}

variable (κ κ' e e' l) in
/-- The pairing `v' ⬝ᵥ A *ᵥ v` of the integer matrix `A` is a duality between the weights
`(κ', e')` and `(κ, e)`, normalised at the highest vector of `l`. -/
structure IsDualPairing (A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ) : Prop where
  /-- The pairing is invariant under `GL n` at all places, over every field of characteristic
  zero. -/
  invariant (R : Type) [Field R] [CharZero R] (g : InfinitePlace E → GL n R)
    (v' : WeylIndex n κ' → R) (v : WeylIndex n κ → R) :
    weylRep κ' e' g *ᵥ v' ⬝ᵥ A.map (↑) *ᵥ weylRep κ e g *ᵥ v = v' ⬝ᵥ A.map (↑) *ᵥ v
  /-- The function of a form of weight `(κ', e')` is the pairing of its value with a translate of
  the highest vector of `l`. Here the pairing is written as a bilinear map; see
  `New.IsDualPairing.ofAlgForm_apply`. -/
  ofAlgForm_eq_bilin (s : n → ℤˣ) (η : AlgForm n κ' e') (x : GInf E s) (g : Gf E n) :
    ofAlgForm (-l) s η (x, g) = (dotProductBilin ℂ ℂ).compl₂ (A.map (↑)).mulVecLin (η.val g)
      (conjWeylRep κ e x (highestVector κ l))
  /-- `A` has an integral left inverse up to the hook number of `κ'`. -/
  exists_mul_eq_hookNumber :
    ∃ C : Matrix (WeylIndex n κ) (WeylIndex n κ') ℤ, ∀ v : WeylIndex n κ → ℂ,
      C.map (↑) *ᵥ A.map (↑) *ᵥ v = (hookNumber κ' (rankAt fun _ ↦ n) : ℂ) • v
  /-- Pairing with `v` is the Hermitian product with a vector of the same norm as `v`. -/
  exists_eq_gramForm (v : WeylIndex n κ → ℂ) :
    ∃ v' : WeylIndex n κ' → ℂ, weylNormSq v' = weylNormSq v ∧
      ∀ u : WeylIndex n κ' → ℂ, u ⬝ᵥ A.map (↑) *ᵥ v = gramForm v' u

end New

end DualWeights
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.SingularForms.CentreCoefficients
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fourier coefficients along the centre of a unipotent radical and their partial means

This file studies the Fourier coefficients `New.Space.Splitting.centreCoeff` of a continuous
function f on the adelic unitary group of W that is left invariant under the rational points. The
coefficients are taken along the centre of the unipotent radical of the stabiliser of an isotropic
frame. The splitting `A` splits off a hyperbolic plane with isotropic vectors u, u', `B` splits off
a frame of p vectors from its complement, and `D` splits off the image k of that frame in W. The
shifts n₊(a), n₋(b) move u and u' along k. The file studies the partial mean f⁺ of the coefficient
along `D` at a p×p matrix T over the shifts n₋(b), and the function φ⁺_g(a) = f⁺(n₊(a) g).
Exchanging u and u' gives f⁻ and φ⁻_g; the functions φ⁺_g and φ⁻_g behave like a function and its
Fourier transform. The file also defines equivariant lifts of local data and representability at the
infinite places for comparing theta integrals.

## Main definitions and results

* `New.Exchange.IsEquivariantLift`: a linear map from local data at `𝔠.ramifiedPlaces` to functions
  on the unitary group of `X`, sending a given submodule of Schwartz–Bruhat functions to automorphic
  functions.
* `New.Space.Splitting.lineShift`, `New.Space.Splitting.partialMean`,
  `New.Space.Splitting.shiftedMean`: the shifts n₊(a), the partial mean f⁺ and the function φ⁺_g.
* `New.Space.Splitting.centreCoeff_eq_mul_of_shiftedMean_eq_smul`,
  `New.Space.Splitting.shiftedMean_symm_eq_smul`: for det T ≠ 0, a relation φ⁺_{g'} = c φ⁺_g passes
  to the coefficients along `D` at the points n₋(b) n₊(a) g and to φ⁻.
* `New.Space.Splitting.partialMean_radicalElement_mul`: singularity. Let f⁺ be invariant under the
  shears at a nonempty set of finite places (`New.Space.Splitting.ShearInvariant`) at all points
  that fix e·k for an adele e (`New.Space.Splitting.frameStabilizer`). Then f⁺(h g) = f⁺(g) for h in
  the adelic radical of the stabiliser of the line of u, whenever g and h g fix e·k. The proof
  compares f⁺ with `New.Space.Splitting.borderedCentreCoeff`.

Notions from other files:
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; `W.Γ` is the group of rational points
  x⁻¹ U(J)(E) x in the adelic unitary group `New.G`.
* `New.Space.Splitting`: a decomposition W = (lE^p ⊕ kE^p) ⊥ iW₀ with dual isotropic frames l, k.
* `New.Space.Splitting.radicalCentre`: z(M) = 1 + k(M − M*)k*ε (ε the standard form), an element of
  the centre of the unipotent radical of the stabiliser of the frame k.
* `New.Exchange.SplitTameChar`: a character of [U(1)] of a given weight, positive at every infinite
  place, with tame part non-trivial exactly on a non-empty finite set S of places disjoint from its
  conjugate.
* `New.Space.Splitting.comp`: From splittings of V over V₀ (rank p) and V₀ over V₁ (rank q), the
  splitting of V over V₁ with frames (k, ik'), (l, il') and embedding ii'.
-/

/-!
## Laws of the Fourier coefficients along the centre of the radical

In this section `H` is the splitting and `D` the function.
-/

/-!
## Equivariant lifts of local data and forms represented at infinite places
Definitions for the comparison of theta integrals attached to a tamely ramified character `𝔠`, with
set of ramified places `𝔠.ramifiedPlaces`; `New.LocProd P` is the product of the completions of E at
the finite places in P.
-/

namespace New.Space.Splitting

/-!
## Coordinates of opposite and composite splittings

A splitting `H : W.Splitting W₂ p` consists of dual isotropic frames `k`, `l` of p vectors and an
embedding of the orthogonal complement `W₂`. Below, `A : W.Splitting W₀ Unit` splits off one line,
`B : W₀.Splitting W₂ p` splits `W₀`, and `A.comp B` is the splitting of `W` whose frame is the line
of `A` followed by the frame of `B`.
-/

/-!
## Shifts of an isotropic line and partial means

The splitting `A` splits off a hyperbolic plane with isotropic vectors u (its frame) and u' (the
frame of `A.symm`), and the frame k of `D` is the image in W of the frame of `B`. The shifts
n₊(a) = `A.lineShift B a` and n₋(b) = `A.symm.lineShift B b` move u and u' along k. Each statement
about `A` has a second form for `A.symm`, with the two signs exchanged.
-/

section PartialMeans

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.IsDualFamily

variable {E n n₁ n₂ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s}
  {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₁ : Space E n₁ s₁} {W₂ : Space E n₂ s₂}

variable [WeilData E] (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)

lemma lineShift_zero : A.lineShift B 0 = 1 := by simp [lineShift]

end PartialMeans

/-!
## Singularity of the partial mean

Invariance under the shears at a nonempty set of places spreads, by strong approximation for the
additive group, first to the centre of the radical for `A` and then to the whole radical.
-/

end New.Space.Splitting
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.Grading
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Graded hermitian spaces X ⊕ J_s, Bessel subgroups, the map T, and c_λ in a frame

A hermitian space `V = X ⊕ J_s` is presented (`New.Grading`) as a space `X` with an orthonormal
basis plus a string of `s` vectors with antidiagonal Gram matrix, whose entries are 1 except `-N`
for the middle vector (`N = N̄ ≠ 0`). The weight, also called grade, is `0` on `X` and `s - 1 - 2i`
on the `i`-th string vector. The grading defines three objects in `U(V)(𝔸)`: the unipotent subgroup
`New.Grading.unipotent`, which raises weights; the embedding `New.Grading.inclX` of `U(X)`; and the
Bessel subgroup `New.Grading.besselGroup`. These are described by matrix entries in rational
coordinates. For a second graded space `V' = X' ⊕ J_(s-1)` the map `T : V → V'`
(`New.Grading.stringMap`) is studied, and separately the matrix coefficient c_λ of a discrete series
is transported to `U(J)` through a frame.

## Main definitions and results

* `New.Grading`: a presentation of `V` in this form, with a constant `genericConst` for the generic
  character.
* `New.Grading.stringMap`: the map between two graded spaces that kills `X` and sends each string
  vector to a multiple of the string vector with the same number (to `0` if there is none). It has
  degree at least `-1` when `s' = s - 1`. `New.Grading.AgreesWithStringMap` is partial agreement
  with it.
* `New.Grading.besselProj`, `New.Grading.exists_besselGroup_proj`,
  `New.Grading.exists_unipotent_mul_inclX`: taking the X-block is a homomorphism from
  `New.Grading.besselGroup` onto U(X) with kernel `New.Grading.unipotent`, split by
  `New.Grading.inclX`.
* `New.isIdempotentKernel_dsCoeffInFrame`: for λ with a large gap, the formal degree times
  `New.HCParam.dsCoeffInFrame l` is an idempotent kernel on `U J` (Schur orthogonality).
* `New.Grading.hasDegreeGe_zero_mul_stringMap_mul_sub`: the Bessel subgroups
  `New.Grading.besselGroup` of both spaces fix `T` modulo degree at least `0`.
* `New.Grading.formAdjoint_stringMap_mul_stringMap_eq_shift`,
  `New.Grading.stringMap_mul_formAdjoint_stringMap_eq_shift`: `T† T` is the shift
  `New.Grading.shift` of `V`, and `T T†` is that of `V'` when the two constants agree;
  `New.Grading.formAdjoint_stringMap_mul_stringMap` states both.

Notions from other files:
* `New.Space`: a hermitian space with a point: a matrix J over E and an x in GL_n(𝔸) such that xᴴJx
  is diag(ε) at the infinite places and 1 at the finite places. `V.Γ` is the group of g whose matrix
  in rational coordinates has entries in E; `New.stdSpace E X` is the definite space on X with point
  1.
* `New.𝔸`: the adele ring of the CM field E, as the product of ℂ^f (one copy of ℂ for each infinite
  place) and the finite adeles.
* `New.G`: the adelic unitary group G = G_∞ × G_f of the form diag(ε) at the infinite places and 1
  at the finite places; `g.adeleMatrix` is the adelic matrix of g.
* `New.IsHermitianInvolution J`: the complex matrix J satisfies J* = J and J² = 1.
* `New.HCParam.HasLargeGap`, `New.HCParam.formalDegree`: for l = 2λ and signs ε on n indices, the
  condition that λ has gap 500n³+A for a natural number A, and the reciprocal of the integral of
  |c_λ|² over U(diag ε) for the compact dual measure.

## Relation to the literature

Known; see `Lib.Weil.Periods.Unfolding` and `Lib.DiscreteSeries.CuspKernel` for sources.

Part of a known construction: adelic points of unitary groups in rational coordinates. See
`Lib.Adelic.Unitary.WeakApproximation`.
-/

noncomputable section

/-!
## Gradings X ⊕ J_s of a hermitian space and their subgroups

All matrix conditions are in rational coordinates (`New.Space.ratCoordMatrix`).
-/

/-!
## Degrees of matrices and entrywise membership in the subgroups

* `New.HasDegreeGe`: a matrix raises weights by at least `d`; degrees add (`New.HasDegreeGe.mul`).
-/

/-!
## The map T, the shift and the string reversal

* `New.Grading.stringReversal`: the involution of the indices that fixes `X` and reverses the
  string.
-/

/-!
## Adjoints in graded coordinates and the projection to U(X)

Matrix computations in a space presented as X plus a string (`New.Grading`).

* `New.Grading.formAdjoint_apply`: the entries of the adjoint `New.Space.formAdjoint` of an adelic
  matrix.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Space

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] {s s' : ℕ} {ε : ι → ℤˣ}
  {ε' : ι' → ℤˣ} {N : E} (V : Space E ι ε) (V' : Space E ι' ε')

variable {V : Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s) (Y' : Grading V' N X' s')

namespace Grading

/-! ### The Bessel subgroup and its projection to U(X) -/

/-- Every element of the Bessel group `New.Grading.besselGroup` is a product na with n in the
unipotent group and a in U(X). -/
lemma exists_unipotent_mul_inclX {g : G E ε} (hg : g ∈ Y.besselGroup) :
    ∃ n ∈ Y.unipotent, ∃ a : G E (1 : X → ℤˣ), g = n * Y.inclX a :=
  ⟨_, Y.mul_inv_inclX_besselProj_mem_unipotent ⟨g, hg⟩, Y.besselProj ⟨g, hg⟩,
    (inv_mul_cancel_right g _).symm⟩

end Grading

end New

/-!
## Rational coordinates of finite adelic points; finite Bessel subgroups

Points of the adelic group of a space `V = (J, x)` are matrices preserving
the standard form of signs `ε`;
`V.ratCoordMatrix g = x g x⁻¹` is the matrix in rational coordinates, and `New.Space.xFin` the
finite part of `x`.

* `New.Grading.besselFin`, `New.Grading.inclXFin`: for `V` presented as `X` plus a string
  (`New.Grading`), the finite parts of the Bessel subgroup `New.Grading.besselGroup` and of the
  embedding `New.Grading.inclX` of `U(X)`.
-/

/-!
## c_λ on U(J) through a frame

The matrix coefficient c_λ = `New.HCParam.dsCoeff` (`l = 2λ`) of a discrete series is defined on
the unitary group `New.USign ε` of the diagonal form with signs `ε`. Let `J` be a hermitian
involution and `p` a frame (`New.DiscreteSeries.SignFrame J ε`), that is, an invertible matrix with
`pᴴ J p = diag ε`.
-/

/-! ## Degree of T, invariance under the Bessel subgroups, and T†T -/

namespace New.Grading

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {s : ℕ} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s) {Y' : Grading V' N X' (s - 1)}

omit [Fintype X] [Fintype X'] in
/-- For s' = s − 1, the map T = `New.Grading.stringMap` lowers weights by at most 1. -/
lemma hasDegreeGe_neg_one_stringMap : HasDegreeGe Y'.gradeOf Y.gradeOf (-1) (Y.stringMap Y') := by
  -- The only entries of T are between string vectors with the same number a, of weights
  -- s - 1 - 2 a and s - 2 - 2 a.
  simp [reindex_equiv Y.indexEquiv, reindex_equiv Y'.indexEquiv, HasDegreeGe, stringMap]
  lia

/-- Let s' = s − 1. For g in `New.Grading.besselGroup` of Y and δ in that of Y', the map δTg − T has
degree at least 0, where T = `New.Grading.stringMap` and δ, g are read in rational coordinates. -/
lemma hasDegreeGe_zero_mul_stringMap_mul_sub {g : G E ε} {δ : G E ε'}
    (hg : g ∈ Y.besselGroup) (hδ : δ ∈ Y'.besselGroup) :
    HasDegreeGe Y'.gradeOf Y.gradeOf 0
      (V'.ratCoordMatrix δ * (Y.stringMap Y' * V.ratCoordMatrix g) - Y.stringMap Y') := by
  -- δTg - T = (δ - 1)Tg + T(g - 1). Here T lowers weights by at most 1 and links only the strings,
  -- and a string entry of δ - 1 or g - 1 raises weights by at least 1.
  set T : Matrix ι' ι (𝔸 E) := Y.stringMap Y'
  have hT : HasDegreeGe Y'.gradeOf Y.gradeOf (-1) T := Y.hasDegreeGe_neg_one_stringMap
  have hT_string (b : ι') (a : ι) (h_ne : T b a ≠ 0) :
      (Y'.indexEquiv.symm b).isRight ∧ (Y.indexEquiv.symm a).isRight := by
    obtain ⟨x | b, rfl⟩ := Y'.indexEquiv.surjective b <;>
      obtain ⟨y | a, rfl⟩ := Y.indexEquiv.surjective a <;> simp_all [T, stringMap]
  have h_left : HasDegreeGe Y'.gradeOf Y.gradeOf 0 ((V'.ratCoordMatrix δ - 1) * T) := by
    refine fun b a hlt ↦ Finset.sum_eq_zero fun y _ ↦ by_contra fun h_ne ↦ ?_
    have hy : Y'.gradeOf b ≤ Y'.gradeOf y := by grind [HasDegreeGe]
    simp_all [Y'.mem_besselGroup_iff.1 hδ b y hy
      (.inr (hT_string y a (right_ne_zero_of_mul h_ne)).1)]
  have h_right : HasDegreeGe Y'.gradeOf Y.gradeOf 0 (T * (V.ratCoordMatrix g - 1)) := by
    refine fun b a hlt ↦ Finset.sum_eq_zero fun z _ ↦ by_contra fun h_ne ↦ ?_
    have hz : Y.gradeOf z ≤ Y.gradeOf a := by grind [HasDegreeGe]
    simp_all [Y.mem_besselGroup_iff.1 hg z a hz (.inl (hT_string b z (left_ne_zero_of_mul h_ne)).2)]
  have h_split : V'.ratCoordMatrix δ * (T * V.ratCoordMatrix g) - T =
      (V'.ratCoordMatrix δ - 1) * T * V.ratCoordMatrix g + T * (V.ratCoordMatrix g - 1) := by
    simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  intro b a hlt
  rw [h_split, Matrix.add_apply, h_right b a hlt,
    h_left.mul (Y.hasDegreeGe_zero_of_mem_besselGroup hg) (zero_add 0).ge b a hlt, add_zero]

/-- Let `s' = s - 1` and `T = Y.stringMap Y'`. The adjoint `T†` of `T` for the two forms kills `X'`
and sends the string vector `b` of `Y'` to a multiple of the string vector `a = b + 1` of `Y`. For
`s` odd the factor is `c` or `1` when the weight of `a` is nonnegative or negative. For `s` even
it is `1`, `-N c`, `c` when the weight of `a` is positive, `-1`, less than `-1`. -/
lemma formAdjoint_stringMap :
    V.formAdjoint V' (Y.stringMap Y') =
      (gradedBlocks Y.indexEquiv Y'.indexEquiv 0
        (Matrix.of fun (a : Fin s) (b : Fin (s - 1)) ↦
          if a.val = b + 1 then
            (if Odd s ↔ s < 2 * a + 1 then 1 else (Y.genericConst : E)) *
              (if 2 * a = s then -N else 1)
          else 0)).map toAdele := by
  -- The entry `(a, b)` is the entry of `T` at the dual indices `s - 2 - b` and `s - 1 - a`, times
  -- an entry of `J⁻¹` and one of `J'`; conjugation fixes `N` and `c`.
  obtain ⟨hN_ne, hN_star⟩ := Y.N_ne_zero_and_star_eq
  have hc_star : star (Y.genericConst : E) = Y.genericConst := Y.genericConst.2.2
  ext i k : 1
  simp only [Y.formAdjoint_apply Y', stringMap, Matrix.map_apply, star_toAdele, ← map_mul]
  -- It remains to compare the rational entries; only those between two string vectors are nonzero.
  refine congrArg toAdele ?_
  obtain ⟨x | a, rfl⟩ := Y.indexEquiv.surjective i <;>
    obtain ⟨y | b, rfl⟩ := Y'.indexEquiv.surjective k <;>
    simp [stringReversal, gradedGram, apply_ite star, hN_star, hc_star]
  grind

/-- Let `T = Y.stringMap Y'`, where `Y'` has a string of length `s - 1`. `T` is the rational map
`V → V'` that kills `X` and sends each string vector of `Y` to a multiple of the one of `Y'` with
the same number (`0` if none). Let `T†` be its adjoint for the two forms. Then `T† T` is `Y.shift`,
the map that kills `X` and the last string vector and moves each other string vector of `Y` to a
multiple of the next one. -/
lemma formAdjoint_stringMap_mul_stringMap_eq_shift :
    V.formAdjoint V' (Y.stringMap Y') * Y.stringMap Y' = Y.shift := by
  -- `T` keeps the number of a string vector and `T†` raises it by one; the factors multiply.
  have h_factor (a b : ℕ) (hab : a = b + 1) :
      (if Odd s ↔ s < 2 * a + 1 then 1 else (Y.genericConst : E)) * (if 2 * a = s then -N else 1) *
          ((if Odd s ↔ 2 * b + 1 < s then 1 else (Y.genericConst : E)) *
            (if 2 * b + 1 = s then -N else 1)) =
        Y.genericConst * (if 2 * b + 1 = s then -N else if 2 * a = s then -N * Y.genericConst else
          1) := by
    grind
  rw [formAdjoint_stringMap, stringMap, shift, ← Matrix.map_mul, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 3
  ext a b
  by_cases hb : b.val < s - 1
  · rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨b, hb⟩ (by simp +contextual [Fin.ext_iff])]
    by_cases hab : a.val = b + 1
    · simpa [hab] using h_factor a b hab
    · simp [hab]
  · -- the last string vector is killed by both sides
    have h_ne (k : Fin (s - 1)) : k.val ≠ b := by omega
    simp [Matrix.mul_apply, h_ne, show a.val ≠ b + 1 by omega]

/-- Let `s' = s - 1`, `T = Y.stringMap Y'` and let `T†` be its adjoint for the two forms. If `Y` and
`Y'` have the same constant of the generic character, `Y'.genericConst = Y.genericConst`, then
`T T†` is the shift `Y'.shift` of `Y'`. -/
lemma stringMap_mul_formAdjoint_stringMap_eq_shift (hc : Y'.genericConst = Y.genericConst) :
    Y.stringMap Y' * V.formAdjoint V' (Y.stringMap Y') = Y'.shift := by
  -- `T†` raises the number of a string vector by one and `T` keeps it; the factors multiply.
  have h_factor (a b : ℕ) (hab : a = b + 1) (ha : a < s) :
      (if Odd s ↔ 2 * a + 1 < s then 1 else (Y.genericConst : E)) *
        (if 2 * a + 1 = s then -N else 1) *
          ((if Odd s ↔ s < 2 * a + 1 then 1 else (Y.genericConst : E)) *
            (if 2 * a = s then -N else 1)) =
        Y.genericConst * (if 2 * b + 1 = s - 1 then -N else if 2 * a = s - 1 then -N *
          Y.genericConst else 1) := by
    grind
  rw [formAdjoint_stringMap, stringMap, shift, hc, ← Matrix.map_mul, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 3
  ext a b
  rw [Matrix.mul_apply,
    Fintype.sum_eq_single ⟨b + 1, by omega⟩ (by simp +contextual [Fin.ext_iff])]
  by_cases hab : a.val = b + 1
  · simpa [hab] using h_factor a b hab (by omega)
  · simp [hab]

/-- Let `Y` present `V` as `X ⊕ J_s` and `Y'` present `V'` as `X' ⊕ J_{s-1}` with the same `N`, each
carrying a constant `c = c̄ ≠ 0`. Let `T = Y.stringMap Y'` be the map `V → V'` that kills `X` and
sends the string vector `a` to `t a` times the string vector of `Y'` with the same number (to `0` if
there is none), where `t a` depends on the parity of `s`, the weight of `a`, `c` and `N`, and let
`T†` be its adjoint for the two hermitian forms. (a) `T† T` is `Y.shift`, the map that kills `X` and
the last string vector and sends each string vector `b` to `-N c`, `-N c²` or `c` times the vector
`b + 1`, according as `b` has weight `0`, `1` or another weight; (b) if
`Y'.genericConst = Y.genericConst`, then `T T†` is the shift `Y'.shift` of `Y'`. -/
lemma formAdjoint_stringMap_mul_stringMap :
    V.formAdjoint V' (Y.stringMap Y') * Y.stringMap Y' = Y.shift ∧
    (Y'.genericConst = Y.genericConst → Y.stringMap Y' * V.formAdjoint V' (Y.stringMap Y') =
      Y'.shift) :=
  ⟨Y.formAdjoint_stringMap_mul_stringMap_eq_shift, Y.stringMap_mul_formAdjoint_stringMap_eq_shift⟩

end New.Grading

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.WeilAction
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Laws of the Weil action of a pair: translations, real points, levels, rational maps

Let `S`, `T` be hermitian spaces (`New.Space`). A pair `p = (g, h)` of adelic points of their
unitary groups acts on `Hom(S, T)` by `x ↦ h x g⁻¹` (`New.G.onHom`). It acts on the Weil
representation of `Hom(S, T)` by `New.pairWeil S T a b p`, the Weil operator times
`New.pairChar a b p = a (det h) / b (det g)`. The file proves that this action preserves the inner
product. It also describes the action of the real points `(x, y)` of the two unitary groups of signs
`s`, `s'` on the Fock space. It then writes maps, the Heisenberg cocycle and the Heisenberg
operators of `Hom(V, V')` in rational coordinates and defines theta lifts.

## Main definitions and results

* `New.pairWeil_of_mem_Gamma`: rational points (`New.Space.Γ`) act by `f ↦ f (h⁻¹ · g)`.
* `New.pairTheta_mul`, `New.continuous_pairTheta`: the theta kernel `New.pairTheta` satisfies
  `pairTheta S T a b f (p * q) = pairTheta S T a b (pairWeil S T a b q f) p`, and it is continuous.
* `New.realPairWeil γ γ'`: the representation on the Fock space `New.PairFock E s s'` of
  `Hom(S, T)`. It is the oscillator operator of `z ↦ y z x⁻¹` times `det y ^ γ * det x ^ (-γ')` at
  each place.
* `New.pairWeil_integrated`, `New.pairWeil_integrated_all`: on `New.Space.integrated _ v f`, the
  vector `f` with its real vacuum replaced by `v`, real points act on `v` by `New.realPairWeil` and
  finite points act on `f`.
* `New.exists_level_pairWeil`: a datum in the finite part `New.Space.finitePart` of `Hom(S, T)` (the
  span of finite Heisenberg translates of the vacuum) is fixed under `New.pairWeil` by a product of
  open subgroups of the two finite adelic unitary groups.
* `New.Space.IsThetaLift`: a family of maps between spaces of forms computes the theta integrals
  between standard positive spaces.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.GInf E s`: the real points, one complex unitary group `U(diag s)` for each infinite place;
  `New.homSigns s s'` is the sign vector `(i, j) ↦ s' i * s j` of `Hom(S, T)`, and `New.realSigns`
  repeats a sign vector at every infinite place.
* `New.Fock.realWeil`: The Weil representation of U(ε) on the Fock space `𝓕 ε`; its multiplier
  `New.Fock.realMultiplier u` is the conjugate of the determinant of the negative block of u.
* `New.blockDiagAlg ε`: the complex matrices that commute with `diag ε`, that is, the block
  diagonal matrices for the partition of the indices by sign; `New.principalMinor y p` is the
  determinant of the block of `y` on the indices that satisfy `p`.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places; `New.Space.Γ` is the group
  of rational points of its unitary group, inside `New.G`.
* `New.AutChar E`: the continuous characters of the norm-one adeles `U(1)(𝔸)` that are trivial on
  rational points; `a`, `b` are such characters.
* `New.Space.hom`: The space `Hom(S, T)` of `n' × n` matrices, indexed by pairs (row, column);
  `New.matrixToVec` reads a matrix as a vector on these pairs.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence`, `Lib.Weil.Fock.OscillatorPair`,
`Lib.Weil.CompactLift.DefiniteThetaLift` and `Lib.Weil.Periods.Unfolding` for sources.
-/

noncomputable section

namespace New

/-!
## Basic laws, translation law and continuity of theta kernels

* `New.G.onHom_mulVec`, `New.G.det_onHom`, `New.G.onHom_mem_Gamma`: matrix, determinant and
  rationality of `New.G.onHom p`.
-/

section PairBasic

open _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.Kronecker _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.New.Space _root_.GRHReadable.New.G

variable {E m m' l l' R : Type*} [Field E] [CMType E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  (p : G E s × G E s') (g : G E s)

/-! ### Matrices as vectors on pairs of indices -/

section

/-! ### The homomorphism to the group of Hom(S, T), and determinants -/

section

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E] (p : G E s × G E s')
  (g : G E s)

attribute [local simp] _root_.GRHReadable.New.kronecker_mulVec_eq_matrixToVec
/-- The image of a pair (g, h) in the unitary group of Hom(S,T) acts on an adelic vector x, read
as an n′ × n matrix, by x ↦ hxg⁻¹. -/
lemma G.onHom_mulVec (x : n' × n → 𝔸 E) :
    (onHom p).adeleMatrix *ᵥ x =
      matrixToVec (p.2.adeleMatrix * vecToMatrix x * p.1⁻¹.adeleMatrix) := by simp

/-- The finite component of `onHom (g, h)` is `h_f ⊗ₖ (g_f⁻¹)ᵀ`. -/
lemma G.onHom_snd :
    ((onHom p).2 : Matrix (n' × n) (n' × n) (𝔸f E)) =
      (p.2.2 : Matrix n' n' (𝔸f E)) ⊗ₖ ((p.1.2⁻¹ : Gf E n) : Matrix n n (𝔸f E))ᵀ := rfl

end

end

attribute [local simp] _root_.GRHReadable.New.kronecker_mulVec_eq_matrixToVec
/-- For a rational n′ × n matrix x, the adelic vector attached to it in the space Hom(S,T) is
the matrix x_T⁻¹ x x_S, with x_S, x_T the points of S and T. -/
lemma Space.vecAtPoint_hom (x : Matrix n' n E) :
    (S.hom T).vecAtPoint (matrixToVec x) = matrixToVec (T.ratMap S x) :=
  -- the inverse of the point of `Hom(S, T)` is `x_T⁻¹ ⊗ₖ x_Sᵀ`, which acts by `y ↦ x_T⁻¹ y x_S`;
  -- the arguments are left to unification, since written out they make elaboration time out
  kronecker_mulVec_eq_matrixToVec ..

/-! ### The Weil action of the pair and the theta kernel -/

end PairBasic

/-!
## The real Weil action of a pair and the kernel property

Real points `(x, y)` of a pair of unitary groups of signs `s`, `s'` act on the Fock space of
`Hom(S, T)`.

* `New.realPairWeil_polyVector`: block diagonal points (`New.blockDiagAlg`) act on the vector
  `New.Fock.polyVector _ P` of a polynomial `P` by a substitution and a character.
* `New.realPairWeil_vacVector`: they act on the vacuum by that character.
-/

/-! ## Open levels fixing finite data -/

end New

/-!
## Maps in rational coordinates, Heisenberg cocycle and theta lifts

A space (`New.Space`) has a Gram matrix `J` over `E` and an adelic point `x`. The Weil
representation of `Hom(V, V')` is written in the adelic coordinates that the points give.

* `New.Space.homAtPoint`: passes from a matrix `w` in rational coordinates to `x'⁻¹ w x`.
* `New.Space.homBicharacter_eq`: the Heisenberg bicharacter in rational coordinates is the
  standard character of a trace.
* `New.Space.homHeisenbergOp`: the Heisenberg operator of a matrix in rational coordinates.
-/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod

section HomAtPoint

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} (V : Space E ι ε)
  (V' : Space E ι' ε') [A : WeilData E] (x y : Matrix ι' ι (𝔸 E))

/-- The additive map sending an adelic matrix w : V → V' in rational coordinates to x'⁻¹wx, its
vector in the adelic coordinates of Hom(V,V'); here x = `V.x` and x' = `V'.x` are the points. -/
def homAtPoint : Matrix ι' ι (𝔸 E) →+ ι' × ι → 𝔸 E :=
  show Matrix ι' ι (𝔸 E) →+ ι' × ι → 𝔸 E from AddMonoidHom.mk'
    (matrixToVec <| V'.x⁻¹.val * · * V.x.val) (by simp [Matrix.mul_add, Matrix.add_mul])

/-- The Heisenberg bicharacter β of Hom(V,V') evaluated at two adelic matrices x, y given in
rational coordinates. -/
abbrev homBicharacter : ℂ :=
  (adelicHeisenberg E (homSigns ε ε')).β (V.homAtPoint V' x) (V.homAtPoint V' y)

end HomAtPoint

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε}
  {V' : Space E ι' ε'} [A : WeilData E]
  (x y : Matrix ι' ι (𝔸 E)) (a : ∀ (n : Type) [Fintype n], AutChar E)

/-- The representation `New.pairWeil` of U(V) × U(V′) on 𝒮(Hom(V, V′)) with the characters `a ι` and
`a ι′`, where ι, ι′ index the bases of V, V′. -/
abbrev twistedPairWeil : G E ε × G E ε' →* 𝒮 (V.hom V') →L[ℂ] 𝒮 (V.hom V') :=
  pairWeil V V' (a ι) (a ι')

/-- The Heisenberg bicharacter of `Hom(V, V')` at two adelic matrices `x`, `y` in rational
coordinates is the standard additive character of `ȷ / 2` times the trace of `y^* x`. Here `y^*`
(`New.Space.formAdjoint`) is the adjoint of `y` for the hermitian forms of `V` and `V'`, and `ȷ`
is the element of the Weil data. -/
lemma homBicharacter_eq :
    V.homBicharacter V' x y =
      stdAddChar E (toAdele (A.j / 2) * (V.formAdjoint V' y * x).trace) := by
  simp [homBicharacter, adelicHeisenberg, homAtPoint, kronecker_mulVec_eq_matrixToVec, formAdjoint,
    map_J_inv, map_J, V.x.val.trace_mul_cycle', Matrix.mul_assoc]

/-- The finite coordinates (`New.finCoord`) of `New.Space.homAtPoint` of `x` form the matrix
`α⁻¹ x'_f⁻¹ x_fin x_f`. Here `x_fin` is the finite part of `x`, `x_f` and `x'_f` are the finite
parts of the points of `V` and `V'` (`New.Space.xFin`), and `α` is the finite idele of the Weil
data. -/
lemma finCoord_homAtPoint :
    finCoord (V.homAtPoint V' x) =
      matrixToVec (A.α⁻¹.val • (V'.xFin⁻¹.val * x.map snd * V.xFin.val)) := by
  funext c
  simp [homAtPoint, matrixToVec, xFin, mul_apply, snd_sum, ← map_inv]

/-- The Heisenberg operator ϱ on 𝒮(Hom(V, V′)) at `New.Space.homAtPoint` of an adelic matrix x :
V → V′ given in rational coordinates. -/
abbrev homHeisenbergOp : 𝒮 (V.hom V') →L[ℂ] 𝒮 (V.hom V') := (V.hom V').ϱ (V.homAtPoint V' x)

/-- A family of maps `k`, indexed by `O`, computes the theta lifts between the standard positive
spaces on ι and ι′. For every polynomial `P` and every linear functional `t` on `WeylIndex ι κ → ℂ`,
there is a linear functional `t'` on `WeylIndex ι' κ → ℂ` with the following property. For every
`o`, `Φ`, `φ` and `h`, take the integral over `g` of θ of `twistedPairWeil (a o) (g, h)` applied to
`P` tensored with `Φ`, times the coefficient of `φ` at `g` taken with `t`. This integral is the
coefficient of `k o Φ φ` at `h` taken with `t'`. -/
def IsThetaLift {O : Type*} (κ : NumberField.InfinitePlace E → ℕ → ℕ)
    (e e' : NumberField.InfinitePlace E → ℤ) (a : O → (n : Type) → [Fintype n] → AutChar E)
    (k : O → ((stdSpace E ι).hom (stdSpace E ι')).finitePart →ₗ[ℂ]
        AlgForm (E := E) ι κ e →ₗ[ℂ] AlgForm ι' κ e') : Prop :=
  ∀ (P : MvPolynomial (NumberField.InfinitePlace E × ι' × ι) ℂ) (t : (WeylIndex ι κ → ℂ) →ₗ[ℂ] ℂ),
    ∃ t' : (WeylIndex ι' κ → ℂ) →ₗ[ℂ] ℂ,
    ∀ (o : O) (Φ : ↥((stdSpace E ι).hom (stdSpace E ι')).finitePart)
      (φ : ↥(AlgForm ι κ e)) (h : G E 1),
    ∫ g : G E 1, θ ((stdSpace E ι).hom (stdSpace E ι'))
          (twistedPairWeil (a o) (g, h)
            (integrated ((stdSpace E ι).hom (stdSpace E ι'))
              (Fock.polyVector (realSigns E (homSigns 1 1)) P) Φ.val)) *
        algFormCoeff 1 t φ g ∂(stdSpace E ι).quotMeasure =
      algFormCoeff 1 t' (k o Φ φ) h

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.FiniteAction
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weil representation of unitary pairs: finite action, sums, negation and change of point

This file studies the Weil representation `New.pairWeil` S T a b of a pair of unitary groups on
data on Hom(S,T). Here S and T are hermitian spaces of ranks n and n′, Hom(S,T) is the space of
n′ × n matrices, and θ denotes the theta functional. The file describes the action of finite points
on named data. It also describes the behaviour of the action and of θ when a space is split as a
sum, when the form of one space is negated, and when a point is moved.

## Main definitions and results

* `New.pairWeil_schrodingerOp_of_mem_supportedOn`: a pair supported on `A` and its conjugate
  (`New.Gf.supportedOn`) replaces `Ψ` by `Ψ (h⁻¹ · g)`, up to an explicit scalar.
* `New.pairWeil_schrodingerOp_of_mem`: an integral pair (`New.stdLevel`) moves `Ψ` and the vector
  together.
* `New.conj_weilMultiplier_of_eq_neg`, `New.exists_theta_negSource`: negation conjugates the
  multiplier and θ, up to a factor; `New.pairWeil_negSource`: it intertwines the actions of the pair
  once the characters are changed.

Notions from other files:
* `New.pairWeil`: The representation ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(`onHom` (g, h)); the
  scalar is `New.pairChar a b (g, h)`.
* `New.weilMultiplier`: Δ(g) = Δ_f(g_f) ∏_τ conj(det d_τ), with d_τ the block of g_τ on the negative
  coordinates.
* `New.Space.boxProd`: the product f₁ ⊠ f₂ of data on two blocks of coordinates.
* `New.Space.ϱ`, `New.Space.ω`, `New.Space.vacElem`: The Heisenberg operators, the Weil
  representation and the vacuum vector of the space of data `New.𝒮 V`.

## Relation to the literature

Known; see `Lib.Weil.DualPair.GaloisLaw` for sources.
-/

noncomputable section

namespace New

/-!
## Action of finite points of a pair on named data

The action `New.pairWeil S T a b` of a pair `(g, h)`, finite or integral at `A`, on named data. Let
`A` be a set of finite places disjoint from its conjugate. A Schwartz–Bruhat function `Ψ` above `A`
(`New.IsSchwartzBruhat`) names the operator `(S.hom T).schrodingerOp A Ψ` on the space of data of
Hom(S, T).

* `New.pairWeil_eq_smul_of_projOn_eq`, `New.SiegelWeil.projOn_pairWeil`: the action on vectors that
  are vacua above `A` (fixed by `New.Space.projOn`).
-/

section PairFinite

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.Kronecker _root_.Unitary _root_.Fintype _root_.GRHReadable.New.Gf _root_.GRHReadable.New.G _root_.GRHReadable.New.Space

variable {E : Type*} [Field E] [CMType E] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {A : Set (FinPlace E)} [WeilData E] {S : Space E n s}
  {T : Space E n' s'} {a b : AutChar E}

/-- The finite multiplier `finMultiplier`, written Δ_f, of the image `G.onHom (g, 1)`, which acts on
Hom(S,T) by x ↦ x g⁻¹, is Δ_f(g_f⁻¹)^(n'), where n' is the rank of the second space. -/
lemma finMultiplier_onHom_left {g : G E s} :
    finMultiplier (G.onHom (s' := s') (g, 1)).2 = finMultiplier g.2⁻¹ ^ card n' := by
  -- `finMultiplier g` is `chiFin (det u)` for `u` saturating `g` or its transpose. If `u` saturates
  -- `g⁻¹`, then `1 ⊗ₖ u` saturates `1 ⊗ₖ g⁻¹`, the transpose of `onHom (g, 1)`, and
  -- `det (1 ⊗ₖ u) = det u ^ card n'`.
  let u : GL n (𝔸f E) := (saturatingElem g.2⁻¹.val).val
  let φ : Matrix n n (𝔸f E) →+* Matrix (n' × n) (n' × n) (𝔸f E) :=
    { toFun u := (1 : Matrix n' n' (𝔸f E)) ⊗ₖ u
      map_one' := one_kronecker_one
      map_mul' u v := by simp [← mul_kronecker_mul]
      map_zero' := kronecker_zero _
      map_add' := kronecker_add _ }
  let Φ : GL n (𝔸f E) →* GL (n' × n) (𝔸f E) := Units.map φ.toMonoidHom
  have h_sat : IsSaturating (Ô E).matrix (Φ g.2⁻¹.val) (Φ u) :=
    (saturatingElem g.2⁻¹.val).prop.map_of_le_comap φ fun x hx i ↦ by
      aesop (add simp Matrix.one_apply)
  have h_transpose : (G.onHom (s' := s') (g, 1)).2.val.val = (φ g.2⁻¹.val.val)ᵀ := by
    aesop (add simp [onHom_snd, Matrix.one_apply])
  have h_det : (Φ u).det = u.det ^ card n' := by simp [Φ, φ, Units.ext_iff, det_kronecker]
  rw [finMultiplier, h_sat.glMultiplier_transpose h_transpose, h_det, map_pow]
  rfl

/-- If the finite part of the image `onHom p` is integral at the places of `A` (lies in
`localIntGL`), then `pairWeil S T a b p` maps a vector fixed by the projection `projOn A` onto vacua
above `A` to a vector that is again fixed by it. -/
lemma SiegelWeil.projOn_pairWeil {f : 𝒮 (S.hom T)} (hf : (S.hom T).projOn A f = f)
    (p : G E s × G E s') (hp : ∀ w ∈ A, (onHom p).2.atPlace w ∈ localIntGL (n' × n) w) :
    (S.hom T).projOn A (pairWeil S T a b p f) = pairWeil S T a b p f := by
  rw [pairWeil_apply, map_smul, ← omega_projOn _ hp, hf]

/-! ### The action on named data -/

end PairFinite

/-!
## Pairs under sums of spaces, negation of a form and change of point

* `New.negSource`: the change of coordinates `x ↦ (1, u⁻¹) x` from Hom(S⁻,T) to Hom(S,T), with
  u ∈ Ô of norm −1 and S⁻ = `S.neg` the space with the negated form; `negSource.map` pulls data
  on Hom(S,T) back to data on Hom(S⁻,T).
* `New.theta_boxProd_target`, `New.theta_boxProd_source`: θ of a product f ⊠ f' of data is
  θ(f)θ(f').
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.KernelDecay
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rapid decay of theta kernels of unitary dual pairs under support conditions

This file proves that the theta kernel `New.pairTheta` of the dual pair U(S) × U(T), acting on
data on Hom(S, T) through `New.pairWeil`, decays rapidly under support conditions on the finite
datum `Ψ`. The kernel is `(g, h) ↦ θ (ω (g, h) φ)`, with `g` in the adelic group of `S` and `h` in
that of `T`. At a point of large height the proof uses short pairs of rational matrices
(`New.IsShortPair`) and the rational maps of rank one `dᵢ ⟨cⱼ, ·⟩` that they span.
`New.modDatum S T 𝔪 Ψ v` is the datum `v ⊗ Ψ ⊗ vac` on `Hom(S, T)`, where `Ψ` is a function on
matrices modulo an ideal `𝔪` prime to its conjugate (`New.Modulus`), and `New.pairTheta` is its
theta kernel on `U(S) × U(T)`.

## Main definitions and results

* `New.pairTheta_decay_of_onto`: rapid decay of the theta kernel on U(T) when Ψ is supported on
  surjective maps.
* `New.pairTheta_decay_of_injective`: rapid decay of the theta kernel on U(S) when Ψ is supported on
  injective maps.
* `New.pairTheta_modDatum_decay`: suppose some place divides `𝔪` and `Ψ` is supported on left
  invertible matrices. Then the kernel decays rapidly in the height of `g`, with polynomial growth
  in the height of `h`.

Notions from other files:
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.
* `New.Space.IsAutomorphic`, `New.Space.IsRapid`: a function F is automorphic if it is continuous,
  left Γ-invariant and right invariant under an open subgroup of G_f; it is rapid if |F(g)|·ht(g)^B
  is bounded for every B, and moderate (`New.Space.IsModerate`) if |F(g)| ≤ C·ht(g)^A for some C and
  A.
* `New.Modulus.liftFn`: A function Ψ of vectors modulo 𝔪 read on finite adelic vectors x: Ψ of the
  reduction of the components of x at the places dividing 𝔪 if these are integral, else 0.
* `New.Space.coordMatrix` (in `Lib.Weil.DualPair.ShortIsotropicVectors`): the coordinates
  `g⁻¹ x⁻¹ c` at an adelic point `g` of a matrix `c` over `E`.
* `New.Space.adelicPoints` (in `Lib.Weil.DualPair.ShortIsotropicVectors`): the span over the
  adeles of the adelic vectors of the elements of a subspace `Z` of `V`.

## Relation to the literature

Theta kernels of unitary dual pairs, with functoriality, seesaw, growth and rapid decay, are known.
Here both spaces are hermitian and act on the maps between them. Decay is proved for data
supported on maps of full rank at split places, using small shifts along a short isotropic vector
instead of Siegel sets. Source: S. Kudla, Seesaw dual reductive pairs, Progr. Math. 46 (1984);
Harris, Kudla, Sweet, Theta dichotomy for unitary groups, J. Amer. Math. Soc. 9 (1996), section 1;
for decay, Kudla, Rallis, A regularized Siegel-Weil formula: the first term identity, Ann. Math. 140
(1994).
-/

noncomputable section

namespace New

section ModularDataDecay

open _root_.GRHReadable.New.Rows _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.IsLocalRing

variable {E n n' : Type} [Field E] [CMType E] {𝔪 : Modulus E} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')

omit [DecidableEq n'] in
/-- Suppose Ψ(y) ≠ 0 forces the matrix of entries of y arranged by e to have a left inverse
modulo 𝔪. Then wherever the adelic lift of Ψ is nonzero, the matrix so arranged is primitive
over O_w at each w dividing 𝔪. -/
lemma Rows.isPrimitiveMatrix_of_liftFn_ne_zero {ι : Type*} {Ψ : (ι → 𝔪.ResidueRing) → ℂ}
    (e : Matrix n' n ι) (h_inv : ∀ y : ι → 𝔪.ResidueRing, Ψ y ≠ 0 → HasLeftInv (e.map y))
    ⦃w : FinPlace E⦄ ⦃x : ι → 𝔸f E⦄ (hw : w ∈ 𝔪.places) (h_ne : 𝔪.liftFn Ψ x ≠ 0) :
    IsPrimitiveMatrix (LocInt w).toSubring ((e.map x).map (evalAt w)) := by
  -- Reduce a left inverse `L` modulo `𝔪` to the residue field at `w` and lift it to the local ring:
  -- the lift times the matrix is invertible, since it is `1` in the residue field.
  obtain ⟨h_int, hΨ⟩ :
      ∃ h : ∀ i : ι, idem 𝔪.places * x i ∈ Ô E, Ψ (fun i ↦ 𝔪.reduction ⟨_, h i⟩) ≠ 0 := by
    simpa only [Modulus.liftFn_apply, dite_ne_right_iff] using h_ne
  obtain ⟨L, hL⟩ := h_inv _ hΨ
  let r : 𝔪.ResidueRing →+* ResidueField (LocInt w) := modulusResidue 𝔪 hw
  let L' : Matrix n n' (LocInt w) := L.map (surjInv residue_surjective ∘ r)
  let Y : Matrix n' n (LocInt w) := e.map fun i ↦ ⟨_, mem_Ô.1 (h_int i) w⟩
  have hL' : L'.map (residue _) = L.map r := Matrix.ext fun _ _ ↦ surjInv_eq ..
  have hY : Y.map (residue _) = (e.map fun i ↦ 𝔪.reduction ⟨_, h_int i⟩).map r :=
    Matrix.ext fun _ _ ↦ (modulusResidue_reduction 𝔪 hw ⟨_, h_int _⟩).symm
  have h_unit : IsUnit (L' * Y) := isUnit_of_mapMatrix (residue _) <| by
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, hL', hY, ← Matrix.map_mul, hL]
    simp
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n (LocInt w), U * (L' * Y) = 1 := h_unit.exists_left_inv
  -- The idempotent `idem 𝔪.places` in the entries of `Y` is `1` at `w`.
  have hY_coe : Y.map (LocInt w).subtype = (e.map x).map (evalAt w) := by
    ext
    simp [Y, hw]
  refine ⟨fun _ _ ↦ idem_mul_mem_Ô.1 (h_int _) w hw, (U * L').map (LocInt w).subtype,
    by simp [IsIntMatrix], ?_⟩
  rw [← hY_coe, ← Matrix.map_mul, Matrix.mul_assoc, hU, Matrix.map_one _ (map_zero _) (map_one _)]

end ModularDataDecay

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.MixedModel
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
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

/-- From a splitting (k, l, ι) of V over V₀, the splitting of Hom(T,V) over Hom(T,V₀) with
frames k⊗J_Tᵀ, l⊗1, ι⊗1. -/
def homTarget : (T.hom V).Splitting (T.hom V₀) (p × n') where
  k := D.k ⊗ₖ T.Jᵀ
  l := D.l ⊗ₖ 1
  i := D.i ⊗ₖ 1
  gram_kk := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  gram_ll := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  gram_lk := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul, ← transpose_mul]
  gram_ii := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  gram_ik := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  gram_il := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  card_eq := by
    simp [D.card_eq]
    ring

section

omit [WeilData E]

lemma homTarget_iAdelic : (D.homTarget T).iAdelic = D.iAdelic ⊗ₖ 1 := by
  simp [iAdelic, ratMap, hom, homTarget, map_kronecker, ← mul_kronecker_mul, ← transpose_mul]

end

/-! ### The mixed model on Hom(V,T) -/

/-! ### The Levi and radical laws -/

end Splitting

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.BesselIntegral
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrals over the Bessel subgroup and the orbits surviving unipotent twists

A hermitian space `V` is graded by `Y`, which presents it as `X` plus a string of `s` vectors, and
`B` is its Bessel (Fourier–Jacobi) subgroup. For a second space `V'` graded by `Y'` with a string of
length `s - 1`, the file determines which terms of a Fourier expansion over rational maps
`w : V → V'` survive the unipotent twists. Each such `w` can be moved to a map of type
`New.Grading.AgreesWithStringMap`, and if that map also survives with degrees `Y'.gradeOf`, then
that map minus `Y.stringMap Y'` has degree `≥ 0`.

## Main definitions and results

* `New.Grading.isCocompact_ratBessel`: the adelic group `B` is compact modulo its rational points.
* `New.Grading.besselMeasure`: the measure that integrates over `B` modulo its rational points.
* `New.Grading.integral_besselMeasure_eq_of_mean`: such an integral is a fixed multiple of an
  integral over `U(X)` modulo its rational points, after averaging over the row of the unipotent
  part.
* `New.Grading.Survives`: no unipotent twist kills the term at `w`.
* `New.Grading.exists_agreesWithStringMap`: a rational `w` that is not killed can be moved by a
  rational unitary element of `V'` to a map of type `New.Grading.AgreesWithStringMap`;
  `New.Grading.agreesWithStringMap_mul_iff`: that element is unique up to `Y'.besselGroup`.
* `New.Grading.hasDegreeGe_of_survives`: a map of type `New.Grading.AgreesWithStringMap` is killed
  unless `w - Y.stringMap Y'` has degree `≥ 0`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.eichlerMap`: `eichlerMap J x u ς` is v ↦ v + h(u, v)x − h(x, v)(u + ςx), h the form of J.
* `New.Space.homBicharacter`: the phase `ψ ((j / 2) tr (y† x))` of two adelic maps `x`, `y`.

## Relation to the literature

Known; see `Lib.Weil.Periods.Unfolding` and `Lib.Adelic.Reduction.FiniteVolume` for sources.
-/

/-!
## The Bessel subgroup, Eichler maps and integrals over [B]

`Y : New.Grading V N X s` presents the hermitian space `V` as `X` plus a string of `s` vectors, with
Gram matrix `gradedGram` built from a nonzero scalar `N : E`, graded by `New.Grading.gradeOf` (0 on
`X`, `s - 1 - 2 i` on the string). `New.Grading.unipotent` is the unipotent group that raises
grades, `New.Grading.inclX` embeds `U(X)`, and `New.Grading.besselGroup` is the Bessel
(Fourier–Jacobi) subgroup `B` that contains both. `Y.genericConst` is a nonzero scalar of `E`
carried by `Y`; with `c` for this scalar, the factors of `Y.shift` are `c`, `-N c` and `-N c²`.

`G E ε` is the adelic group containing the isometries of `V`; `U(X)` is `G E (1 : X → ℤˣ)`, the
group of the definite space `stdSpace E X`. `New.Space.ratCoordMatrix` is the matrix `x g x⁻¹` of
`g` in rational coordinates.

`Subgroup.quotMeasure` is the measure that integrates invariant functions over the quotient by a
subgroup (Haar measure times a cutoff). `New.IsContPeriodic` says that a function is continuous and
periodic under a subgroup of translations, and `New.quotMean` is its mean over the quotient.
-/

namespace New.Grading

open _root_.GRHReadable.New.Space _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Fintype

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-- Let `J` be the Gram matrix of `V` mapped to the adeles, and `h(v, w) = vᴴ J w` its form. Let
`x` be supported in grades above `max 0 k` (hypothesis `hx`) and `y` in grade `-k` (hypothesis
`hy`). Then the Eichler map of `x`, `y` and `h(y, y) / 2` is the matrix, in rational coordinates,
of an element of the unipotent group `Y.unipotent`. -/
lemma exists_ratCoordMatrix_eq_eichlerMap (x y : ι → 𝔸 E) (k : ℤ)
    (hx : ∀ p : ι, Y.gradeOf p ≤ 0 ⊔ k → x p = 0)
    (hy : ∀ q : ι, Y.gradeOf q ≠ -k → y q = 0) :
    let J : Matrix ι ι (𝔸 E) := V.J.map toAdele
    ∃ u ∈ Y.unipotent, V.ratCoordMatrix u = eichlerMap J x y (toAdele 2⁻¹ * star y ⬝ᵥ J *ᵥ y) := by
  intro J
  have herm : Jᴴ = J := V.isHermitian_J.map _ fun a ↦ (star_toAdele a).symm
  -- `J` pairs the grades `a` and `-a`: entry `a` of `z* J` is `z̄` at the dual index `σ a`, of
  -- grade `-grade a`, times an entry of the Gram matrix.
  have h_vecMul (z : ι → 𝔸 E) (a : ι) : (star z ᵥ* J) a =
      star z (Y.stringReversal a) * gradedGram Y.indexEquiv N (Y.stringReversal a) a :=
    Y.vecMul_J_apply (star z) a
  -- A vector `z` that vanishes at the duals of the grades above `max 0 k` (where `x` lives) is
  -- orthogonal to `x`. This applies to `x` itself, of positive grades, and to `y`, of grade `-k`.
  have orth_x (z : ι → 𝔸 E) (hz : ∀ a : ι, ¬Y.gradeOf a ≤ 0 ⊔ k → z (Y.stringReversal a) = 0) :
      star z ⬝ᵥ J *ᵥ x = 0 := by
    rw [dotProduct_mulVec, dotProduct]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : Y.gradeOf a ≤ 0 ⊔ k
    · rw [hx a ha, mul_zero]
    · rw [h_vecMul, Pi.star_apply, hz a ha, star_zero, zero_mul, zero_mul]
  have h_iso : star x ⬝ᵥ J *ᵥ x = 0 := orth_x x fun a ha ↦ hx _ (by grind [gradeOf_stringReversal])
  have h_orth : star y ⬝ᵥ J *ᵥ x = 0 := orth_x y fun a ha ↦ hy _ (by grind [gradeOf_stringReversal])
  -- The form is hermitian, so `h(y, y)` is fixed by `star` and is the trace of its half.
  have half : toAdele 2⁻¹ * star y ⬝ᵥ J *ᵥ y + star (toAdele 2⁻¹ * star y ⬝ᵥ J *ᵥ y) =
      star y ⬝ᵥ J *ᵥ y := by
    norm_num [star_mul', star_dotProduct_mulVec_comm herm y y, star_toAdele, ← add_mul, ← map_add]
  obtain ⟨u, hu⟩ : ∃ u : G E ε,
      V.ratCoordMatrix u = eichlerMap J x y (toAdele 2⁻¹ * star y ⬝ᵥ J *ᵥ y) :=
    V.toRatCoords.surjective.exists.mp (New.exists_unitary_eq_eichlerMap herm h_iso h_orth half)
  refine ⟨u, ?_, hu⟩
  -- `u - 1 = x (y* J) - (y + ς x) (x* J)`. Its entry `(i, l)` needs `x i ≠ 0` and `y (σ l) ≠ 0`, or
  -- `(y + ς x) i ≠ 0` and `x (σ l) ≠ 0`; either forces `grade i > grade l`.
  have h_sub (ς : 𝔸 E) : eichlerMap J x y ς - 1 =
      vecMulVec x (star y ᵥ* J) - vecMulVec (y + ς • x) (star x ᵥ* J) := by
    rw [eichlerMap]
    abel
  rw [Y.mem_unipotent, hu, h_sub, HasDegreeGe]
  intro i l h_grade
  have dual_grade : Y.gradeOf (Y.stringReversal l) = -Y.gradeOf l := Y.gradeOf_stringReversal l
  have first_term : x i * (star y ᵥ* J) l = 0 := by
    by_cases hi : Y.gradeOf i ≤ 0 ⊔ k
    · rw [hx i hi, zero_mul]
    · rw [h_vecMul, Pi.star_apply, hy _ (by omega), star_zero, zero_mul, mul_zero]
  have second_term (ς : 𝔸 E) : (y + ς • x) i * (star x ᵥ* J) l = 0 := by
    by_cases hl : Y.gradeOf (Y.stringReversal l) ≤ 0 ⊔ k
    · rw [h_vecMul, Pi.star_apply, hx _ hl, star_zero, zero_mul, mul_zero]
    · rw [Pi.add_apply, Pi.smul_apply, hy i (by omega), hx i (by omega), smul_zero, add_zero,
        zero_mul]
  rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply, first_term, second_term, sub_zero]

/-- The row of `n` over which the integral over the Bessel group is averaged: at `(j, x)` it is
`Y.genericConst` times the entry of `n - 1`, in rational coordinates, in the row of the grade-1
index `v j` and the column of the basis vector `x` of `X`. -/
noncomputable def besselRow {q : Type*} (v : q ↪ {l : ι // Y.gradeOf l = 1}) (n : G E ε)
    (p : q × X) : 𝔸 E :=
  ↑Y.genericConst * (V.ratCoordMatrix n - 1) (v p.fst) (Y.indexEquiv (.inl p.snd))

omit [Fintype X] in
/-- On the unipotent group the row adds: the row of `n * m` is the row of `n` plus that of `m`.
The cross term `(n - 1) (m - 1)` raises grades by at least `2`, while the row has entries from
grade `0` to grade `1`. -/
lemma besselRow_mul_of_mem_unipotent {q : Type*} (v : q ↪ {l : ι // Y.gradeOf l = 1})
    {n m : G E ε} (hn : n ∈ Y.unipotent) (hm : m ∈ Y.unipotent) :
    Y.besselRow v (n * m) = Y.besselRow v n + Y.besselRow v m := by
  funext p
  have cross : HasDegreeGe Y.gradeOf Y.gradeOf (1 + 1)
      ((V.ratCoordMatrix n - 1) * (V.ratCoordMatrix m - 1)) :=
    (Y.mem_unipotent.mp hn).mul (Y.mem_unipotent.mp hm) le_rfl
  have h_expand : V.ratCoordMatrix (n * m) - 1 = (V.ratCoordMatrix n - 1) +
      (V.ratCoordMatrix m - 1) + (V.ratCoordMatrix n - 1) * (V.ratCoordMatrix m - 1) := by
    rw [map_mul]
    noncomm_ring
  have h_grade : Y.gradeOf (v p.fst) < Y.gradeOf (Y.indexEquiv (.inl p.snd)) + (1 + 1) := by
    simp [(v p.fst).property]
  have h_cross_entry : ((V.ratCoordMatrix n - 1) * (V.ratCoordMatrix m - 1))
      (v p.fst) (Y.indexEquiv (.inl p.snd)) = 0 := cross _ _ h_grade
  simp only [besselRow, h_expand, Matrix.add_apply, h_cross_entry, add_zero, mul_add, Pi.add_apply]

/-- The Eichler map of `x`, the indicator of the grade-1 indices, and of `y`, which on each basis
vector `x'` of `X` is `Y.genericConst⁻¹` times the sum of the conjugates `b̄ (j, x')` and vanishes
on the string, has row `b`, whatever its last argument `ς`. -/
lemma besselRow_eq_of_ratCoordMatrix_eq_eichlerMap {q : Type*} [Fintype q]
    (v : q ↪ {l : ι // Y.gradeOf l = 1}) (b : q × X → 𝔸 E) (ς : 𝔸 E) {u : G E ε}
    (hu : V.ratCoordMatrix u = eichlerMap (V.J.map toAdele) (Pi.single 1 1 ∘ Y.gradeOf)
      (fun l : ι ↦ ∑ k : q × X,
        (if l = Y.indexEquiv (.inl k.snd) then ↑(Y.genericConst : E)⁻¹ else 0) * star (b k)) ς) :
    Y.besselRow v u = b := by
  funext ⟨j, x'⟩
  -- There is at most one index of grade `1`, as the grades `s - 1 - 2 i` of the string differ.
  have string_grade_inj (a₁ : Fin s) (h₁ : (s : ℤ) - 1 - 2 * (a₁ : ℕ) = 1) (a₂ : Fin s)
      (h₂ : (s : ℤ) - 1 - 2 * (a₂ : ℕ) = 1) : a₁ = a₂ := Fin.ext (by omega)
  have grade_one_subsingleton : Subsingleton {l : ι // Y.gradeOf l = 1} := by
    constructor
    simpa [reindex_equiv Y.indexEquiv] using string_grade_inj
  have q_subsingleton : Subsingleton q := v.injective.subsingleton
  set x : ι → 𝔸 E := Pi.single 1 1 ∘ Y.gradeOf
  set y : ι → 𝔸 E := fun l ↦ ∑ k : q × X,
    (if l = Y.indexEquiv (.inl k.snd) then ↑(Y.genericConst : E)⁻¹ else 0) * star (b k)
  -- The row at `(j, x')` is `Y.genericConst` times
  -- `x (v j) (ȳ J) x' - (y + ς x) (v j) (x̄ J) x'`, where:
  have h_x : x (v j) = 1 := by simp [x, (v j).property]
  have h_xJ : (star x ᵥ* V.J.map toAdele) (Y.indexEquiv (.inl x')) = 0 := by
    simp [x, Y.vecMul_J_apply, stringReversal]
  have h_yJ : (star y ᵥ* V.J.map toAdele) (Y.indexEquiv (.inl x')) = ↑(Y.genericConst : E)⁻¹ * b
    (j, x') := by
    simp [y, Y.vecMul_J_apply, stringReversal, gradedGram, Y.genericConst.property, sum_prod_type,
      sum_subsingleton _ j]
  simp [besselRow, hu, eichlerMap, vecMulVec_apply, h_x, h_xJ, h_yJ, ← mul_assoc, ← map_mul,
    Y.genericConst.property]

/-- Eichler maps translate the row. There is a continuous family `u b` of elements of the unipotent
group, indexed by the row vectors `b`, such that the row of `n * u b` is `b` plus the row of `n`
for every unipotent `n`; `u b` is the Eichler map of
`New.Grading.besselRow_eq_of_ratCoordMatrix_eq_eichlerMap`. -/
lemma exists_continuous_unipotent_besselRow_mul {q : Type*} [Fintype q]
    (v : q ↪ {l : ι // Y.gradeOf l = 1}) :
    ∃ u : (q × X → 𝔸 E) → G E ε, Continuous u ∧ (∀ b : q × X → 𝔸 E, u b ∈ Y.unipotent) ∧
      ∀ n : G E ε, n ∈ Y.unipotent → ∀ b : q × X → 𝔸 E,
        Y.besselRow v (n * u b) = b + Y.besselRow v n := by
  -- `x` is the indicator of grade `1`, and `y b` lives on `X`, in grade `0`.
  let J : Matrix ι ι (𝔸 E) := V.J.map toAdele
  let x : ι → 𝔸 E := Pi.single 1 1 ∘ Y.gradeOf
  let y (b : q × X → 𝔸 E) (l : ι) : 𝔸 E := ∑ k : q × X,
    (if l = Y.indexEquiv (.inl k.snd) then ↑(Y.genericConst : E)⁻¹ else 0) * star (b k)
  have x_supp (p : ι) (hp : Y.gradeOf p ≤ 0 ⊔ 0) : x p = 0 :=
    Pi.single_eq_of_ne (by omega : Y.gradeOf p ≠ 1) 1
  have y_supp (b : q × X → 𝔸 E) (l : ι) (hl : Y.gradeOf l ≠ -0) : y b l = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have l_ne : l ≠ Y.indexEquiv (.inl k.snd) := by
      rintro rfl
      exact hl (Y.gradeOf_inl k.snd)
    rw [ite_eq_right l_ne, zero_mul]
  have exists_u (b : q × X → 𝔸 E) : ∃ u ∈ Y.unipotent,
      V.ratCoordMatrix u = eichlerMap J x (y b) (toAdele 2⁻¹ * star (y b) ⬝ᵥ J *ᵥ y b) :=
    Y.exists_ratCoordMatrix_eq_eichlerMap x (y b) 0 x_supp (y_supp b)
  choose u u_mem u_mat using exists_u
  have u_cont : Continuous u :=
    V.isEmbedding_ratCoordMatrix.continuous_iff.mpr
      ((continuous_congr u_mat).mpr (by fun_prop [eichlerMap]))
  refine ⟨u, u_cont, u_mem, fun n hn b ↦ ?_⟩
  have h_add : Y.besselRow v (n * u b) = Y.besselRow v n + Y.besselRow v (u b) :=
    Y.besselRow_mul_of_mem_unipotent v hn (u_mem b)
  have row_u : Y.besselRow v (u b) = b :=
    Y.besselRow_eq_of_ratCoordMatrix_eq_eichlerMap v b _ (u_mat b)
  rw [h_add, row_u, add_comm]

omit [DecidableEq X] in
/-- A continuous function `F` on the adelic vectors that is periodic under the rational vectors
differs from its mean by a function of integral `0` modulo the rational vectors, also after a
translation by any `c`. -/
lemma integral_add_sub_quotMean_eq_zero {q : Type*} [Fintype q] {F : (q × X → 𝔸 E) → ℂ}
    (hF : IsContPeriodic (ratVectors E (q × X)) F) (c : q × X → 𝔸 E) :
    ∫ b : q × X → 𝔸 E, F (b + c) - quotMean (ratVectors E (q × X)) F
      ∂(ratVectors E (q × X)).quotMeasure = 0 := by
  -- The translate of `F` by `c` is periodic with the same mean.
  have periodic : IsContPeriodic (ratVectors E (q × X)) (fun b ↦ F (b + c)) :=
    hF.imp (by fun_prop) (by simp +contextual [add_assoc])
  rw [← quotMean_translate hF, ← average_quotMeasure_eq_quotMean _ volume periodic,
    integral_sub_average]

end New.Grading

/-!
## Rational maps surviving unipotent twists

`New.Grading.gradeOf` is the weight of a basis vector and `New.Grading.stringReversal` the dual
index. `New.HasDegreeGe w' w d x` says that `x` raises weights by at least `d`.
`New.Space.formAdjoint` is the adjoint `†`. `New.Grading.stringMap` is the standard map `T` of
degree `-1`. `New.Grading.AgreesWithStringMap` is agreement with `T` in negative degree on the
vectors of positive weight.
-/

section SurvivingOrbit

namespace New.Grading

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.GRHReadable.Finite _root_.Finite

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {s : ℕ} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s) (Y' : Grading V' N X' (s - 1)) [WeilData E]

omit [WeilData E] [Fintype X] in
/-- Let `k` be an index of `Y'` whose weight is at least `0` if `k` is on the string and at least
`1` otherwise; as the weight off the string is `0`, `k` is on the string. Write `T` for
`Y.stringMap Y'`. There is an index `a` of `Y` with (a) weight one more than `k`; (b) `T k a` a
unit; (c) for every `w` of type `AgreesWithStringMap` and every row `m` that vanishes in weights
above that of `k`, the product of `m` with column `a` of `w` is `m k * T k a`. -/
lemma exists_gradeOf_succ_isUnit_stringMap (k : ι')
    (hk : (if (Y'.indexEquiv.symm k).isRight then 0 else 1) ≤ Y'.gradeOf k) :
    ∃ a : ι,
      Y.gradeOf a = Y'.gradeOf k + 1 ∧
      IsUnit (Y.stringMap Y' k a) ∧
      ∀ {w : Matrix ι' ι (𝔸 E)}, Y.AgreesWithStringMap Y' w → ∀ m : ι' → 𝔸 E,
        (∀ l : ι', Y'.gradeOf l ≤ Y'.gradeOf k ∨ m l = 0) →
        m ⬝ᵥ (fun l : ι' ↦ w l a) = m k * Y.stringMap Y' k a := by
  -- `k` lies on the string: off it the weight is `0` and the hypothesis asks for weight `≥ 1`.
  obtain ⟨x' | k', rfl⟩ := Y'.indexEquiv.surjective k
  · simp at hk
  -- Take for `a` the index at the same position of the longer string.
  refine ⟨Y.indexEquiv (.inr ⟨k', by omega⟩), ?_, ?_, ?_⟩
  · simp
    omega
  · simp [stringMap] at hk ⊢
    grind [Y.N_ne_zero_and_star_eq]
  · -- Up to the weight of `k`, column `a` of `w` is that of `stringMap`, whose only entry is in
    -- row `k`.
    intro w hw m hm
    simp [reindex_equiv Y.indexEquiv, reindex_equiv Y'.indexEquiv, stringMap, dotProduct]
      at hk hw hm ⊢
    grind [sum_eq_single k', sum_eq_zero]

omit [WeilData E] in
/-- Let `w` be of type `New.Grading.AgreesWithStringMap` and let `γ` lie in `Y.besselGroup`. Then
`δ w γ` is again of type `AgreesWithStringMap` exactly when `δ` lies in `Y'.besselGroup`. Here `δ`
and `γ` are taken in rational coordinates. -/
lemma agreesWithStringMap_mul_iff {w : Matrix ι' ι (𝔸 E)} {γ : G E ε} (hγ : γ ∈ Y.besselGroup)
    (hw : Y.AgreesWithStringMap Y' w) (δ : G E ε') :
    Y.AgreesWithStringMap Y' (V'.ratCoordMatrix δ * (w * V.ratCoordMatrix γ)) ↔ δ ∈
      Y'.besselGroup := by
  -- Write `δ * (w * γ) - stringMap = δ * (w - stringMap) * γ + (δ * stringMap * γ - stringMap)`,
  -- with `δ` and `γ` of degree `≥ 0`; the last term has degree `≥ 0` by
  -- `hasDegreeGe_zero_mul_stringMap_mul_sub`.
  have of_mem {δ : G E ε'} (hδ : δ ∈ Y'.besselGroup) :
      Y.AgreesWithStringMap Y' (V'.ratCoordMatrix δ * (w * V.ratCoordMatrix γ)) := by
    grind [→ hasDegreeGe_zero_of_mem_besselGroup, → hasDegreeGe_zero_mul_stringMap_mul_sub,
      Matrix.mul_apply, Matrix.sub_apply, HasDegreeGe, hasDegreeGe_neg_one_stringMap]
  have agrees : Y.AgreesWithStringMap Y' (w * V.ratCoordMatrix γ) := by
    simpa using of_mem (one_mem _)
  refine ⟨fun hδ ↦ Y'.mem_besselGroup_iff_sub_one.mpr fun b ↦ ?_, of_mem⟩
  -- Show that the entry `(b, k)` of `δ - 1` vanishes, by downward induction on the weight of `k`.
  refine int_weight_induction (fun l : ι' ↦ -Y'.gradeOf l) fun k ih hk hbk ↦ ?_
  obtain ⟨a, ha, unit, col⟩ := Y.exists_gradeOf_succ_isUnit_stringMap Y' k hk
  -- By `ih`, row `b` of `δ - 1` vanishes in the weights above that of `k`.
  have h_row : ∀ l : ι', Y'.gradeOf l ≤ Y'.gradeOf k ∨ (V'.ratCoordMatrix δ - 1) b l = 0 := by
    grind
  -- The entry `(b, a)` of `(δ - 1) * (w * γ)` is this entry times a unit (`col`, using `ih`), and
  -- it vanishes because `δ * (w * γ)` and `w * γ` both agree with `stringMap` there.
  rw [← unit.mul_left_eq_zero, ← col agrees _ h_row, ← Matrix.mul_apply', Matrix.sub_mul]
  show (V'.ratCoordMatrix δ * (w * V.ratCoordMatrix γ) -
      (1 : Matrix ι' ι' (𝔸 E)) * (w * V.ratCoordMatrix γ)) b a = 0
  simp (disch := grind) [hδ b a, agrees b a]

end New.Grading

end SurvivingOrbit
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.PointLattice
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The lattice of a finite point of a graded space

A finite point `x` of the unitary group of a hermitian space `V` gives a self-dual lattice
`New.Space.lattice` over `Ô`, spanned by the orthonormal frame `V.xFin * x`. A grading
(`New.Grading`) writes `V = X ⊕ X^⊥`, where `X^⊥` is spanned by the string. The lattice has an
intersection `Λ'⁻` with `X^⊥` (`New.Grading.latticeMinus`) and a projection `Λ'⁺` to `X^⊥`
(`New.Grading.latticePlus`); `Λ⁻` is the intersection for the point `1`.

* `New.Space.mem_lattice_iff_formFin`: the lattice of a point is self-dual.
* `New.Space.lattice_eq_iff`: two points have the same lattice if and only if they differ by an
  integral unitary matrix.
* `New.Grading.mem_latticeMinus_iff_formFin`, `New.Grading.mem_latticePlus_iff_formFin`: the
  intersection and the projection are dual to each other.
* `New.Grading.exists_lattice_inclXFin_mul_eq`: lattices of points with the same intersection with
  `X^⊥` are conjugate under the unitary group of `X`, assuming `[HasPrimitiveRoot5040 E]`.

Notions from other files:
* `𝔸f E`, `Ô E`: the finite adeles of the CM field `E` and their subring of integral adeles.
* `Gf E ι`, `stdLevel E ι`: the matrices `g` over `𝔸f E` with `gᴴ g = 1`, and those with integral
  entries.
* `Space E ι ε`: a Gram matrix `V.J` over `E` with a frame `V.xFin` over `𝔸f E` in which the form is
  standard; `V.ratCoordMatrixFin g` is the matrix `V.xFin * g * V.xFin⁻¹`.
* `Grading V N X s`: an identification `Y.indexEquiv` of the basis indices with `X ⊕ Fin s`, for
  which the form is standard on `X` and the string of `s` vectors is orthogonal to `X`.

## Relation to the literature

The results are known: duality of lattices, and Witt's theorem for unimodular hermitian lattices.
Sources: O'Meara, Introduction to Quadratic Forms; Jacobowitz, Hermitian forms over local fields
(1962).
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Pointwise

noncomputable section

namespace New

section

variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- An inclusion `c • A ≤ B` of lattices of finite adelic vectors can be checked on the vectors of
`A`. -/
lemma smul_le_iff_forall {c : 𝔸f E} {A B : Submodule (Ô E) (ι → 𝔸f E)} :
    c • A ≤ B ↔ ∀ y ∈ A, c • y ∈ B :=
  Submodule.map_le_iff_le_comap

/-- A matrix `P` over the finite adeles with a left inverse (`HasLeftInv P`) is primitive (integral
with an integral left inverse) if, for every vector `c`, the vector `P c` is integral if and only
if `c` is. -/
lemma isPrimitiveMatrix_of_mulVec_mem_iff {κ : Type} [Fintype κ] [DecidableEq κ]
    {P : Matrix ι κ (𝔸f E)} (h_inv : HasLeftInv P)
    (h_int : ∀ c : κ → 𝔸f E, (∀ i : ι, (P *ᵥ c) i ∈ Ô E) ↔ ∀ j : κ, c j ∈ Ô E) :
    IsPrimitiveMatrix (Ô E) P := by
  -- Some invertible `b` makes `P * b` primitive, with left inverse `L`. Then `b` is integral.
  obtain ⟨b, -, hPb_int : IsIntMatrix (Ô E) (P * b.val), L, hL_int : IsIntMatrix (Ô E) L,
    hLb : L * (P * b.val) = 1⟩ := isValuationPair_Ô.exists_isPrimitiveMatrix_mul h_inv
  have hP : IsIntMatrix (Ô E) P :=
    fun i j ↦ by simpa using (h_int (Pi.single j 1)).2 (single_mem_intVectors j) i
  have hb : IsIntMatrix (Ô E) b.val := fun i j ↦ by
    have h_col : ∀ k : ι, (P *ᵥ b.val.col j) k ∈ Ô E := fun k ↦ by
      simpa [mulVec, dotProduct, Matrix.mul_apply] using hPb_int k j
    exact (h_int (b.val.col j)).1 h_col i
  refine ⟨hP, b.val * L, hb.mul hL_int, ?_⟩
  calc b.val * L * P = b.val * (L * (P * b.val)) * b⁻¹.val := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hLb, Matrix.mul_one, Units.mul_inv]

namespace Space

variable {ε : ι → ℤˣ} (V : Space E ι ε)

variable {V} {x x' g : Gf E ι} {y z : ι → 𝔸f E}

/-- For a finite point `x`, the frame `V.xFin * x` is orthonormal for the form of `V`. -/
lemma gram_xFin_mul_eq_one (x : Gf E ι) :
    (V.xFin * x.val).valᴴ * V.J.map (algebraMap E (𝔸f E)) * (V.xFin * x.val).val = 1 :=
  gram_mul_of_gram_eq V.gram_xFin x.2

/-- The Gram matrix of `V` is `g⁻¹ᴴ g⁻¹` for the orthonormal frame `g = V.xFin * x`. -/
lemma gram_frame_inv (x : Gf E ι) :
    (V.xFin * x.val)⁻¹.valᴴ * (V.xFin * x.val)⁻¹.val = V.J.map (algebraMap E (𝔸f E)) := by
  simpa only [mul_one] using gram_inv_of_gram_eq (gram_xFin_mul_eq_one x)

/-- The matrix of a finite point `g` in rational coordinates preserves the Gram matrix of `V`. -/
lemma ratCoordMatrixFin_isometry (g : Gf E ι) :
    (V.ratCoordMatrixFin g)ᴴ * V.J.map (algebraMap E (𝔸f E)) * V.ratCoordMatrixFin g =
      V.J.map (algebraMap E (𝔸f E)) :=
  -- By definition this matrix is `(V.xFin * g) * V.xFin⁻¹`.
  gram_mul_of_gram_eq (x := V.xFin * g.val) (gram_xFin_mul_eq_one g)
    (gram_inv_of_gram_eq V.gram_xFin)

end Space

end

namespace Grading

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [DecidableEq X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-- The finite part of the matrix `Y.stringMap Y'` (the second component of each of its entries),
acting on vectors: the map between two graded spaces that kills `X` and sends each string vector to
a multiple of the string vector with the same number. -/
def stringMapFin {X' ι' : Type} [Fintype ι'] [DecidableEq ι'] [DecidableEq X'] {ε' : ι' → ℤˣ}
    {s' : ℕ} {V' : Space E ι' ε'} (Y' : Grading V' N X' s') : (ι → 𝔸f E) →ₗ[𝔸f E] ι' → 𝔸f E :=
  ((Y.stringMap Y').map Prod.snd).mulVecLin

end Grading

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.GradedLattice
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Iwasawa decomposition for the flag of the grades

`New.Grading.exists_isGraded`: let `V` be a hermitian space over a CM field with a primitive root of
unity of order 5040, with a grading `Y` of its basis. Every point of the finite adelic unitary group
is moved by some unipotent element to a point whose lattice is graded.

The lattice has a basis that does not lower grades (Hermite form). Witt's theorem over `Ô` corrects
it so that its Gram matrix is that of its part of degree `0`
(`New.Grading.exists_gram_mul_eq_gram_degreeZeroPart`).

The map between the corrected basis and that part is a unipotent isometry.

Notions from other files:
* `New.Grading`: an indexing of the basis of a hermitian space by `X` and a string of `s` vectors in
  which the Gram matrix `V.J` is the standard one, `gradedGram Y.indexEquiv N`, with constant `N`
  (and `V.J⁻¹` is the one with constant `N⁻¹`); it gives every index a grade `Y.gradeOf i`.
* `New.HasDegreeGe w' w d A`: the entry `A i k` is `0` whenever `w' i < w k + d`.
* `New.intGL ι (Ô E)`: the invertible matrices with entries in the integral finite adeles `Ô E`
  whose inverse has entries there too.
* `New.Space.lattice V x`: the vectors whose coordinates in the frame `V.xFin * x` are integral,
  where `x` is a finite adelic unitary matrix.
* `New.Grading.IsGraded`: a lattice contains the part in each grade of each of its vectors.

## Relation to the literature

Known result: the Iwasawa decomposition of an unramified unitary group. Source: J. Tits, Reductive
groups over local fields, Proc. Sympos. Pure Math. 33 (1979), 3.3.2.
-/

open _root_.GRHReadable.Matrix _root_.Matrix

noncomputable section

namespace New

section DegreeZeroPart

variable {R ι ι' ι'' : Type*} [CommRing R] {w : ι → ℤ} {w' : ι' → ℤ} {w'' : ι'' → ℤ}

/-- The part of degree `0` of a matrix `A`, for weights `w'` on the rows and `w` on the columns:
the entries `(i, k)` with `w' i = w k` are kept and the others are replaced by `0`. -/
def degreeZeroPart (w' : ι' → ℤ) (w : ι → ℤ) (A : Matrix ι' ι R) : Matrix ι' ι R :=
  of fun i k ↦ if w' i = w k then A i k else 0

lemma degreeZeroPart_apply (A : Matrix ι' ι R) (i : ι') (k : ι) :
    degreeZeroPart w' w A i k = if w' i = w k then A i k else 0 := rfl

lemma hasDegreeGe_degreeZeroPart (A : Matrix ι' ι R) :
    HasDegreeGe w' w 0 (degreeZeroPart w' w A) :=
  fun i k h_lt ↦ by rw [degreeZeroPart_apply, ite_eq_right (by lia)]

/-- If `A i k = 0` whenever `w' i < w k`, then removing the part of degree `0` from `A` leaves a
matrix whose entries vanish whenever `w' i ≤ w k`. -/
lemma HasDegreeGe.sub_degreeZeroPart {A : Matrix ι' ι R} (hA : HasDegreeGe w' w 0 A) :
    HasDegreeGe w' w 1 (A - degreeZeroPart w' w A) := by
  grind [HasDegreeGe, degreeZeroPart_apply, Matrix.sub_apply]

lemma degreeZeroPart_one [DecidableEq ι] : degreeZeroPart w w (1 : Matrix ι ι R) = 1 := by
  ext i k
  grind [degreeZeroPart_apply, Matrix.one_apply_ne]

/-- On matrices of degree at least `0` (the entry `(i, k)` vanishes where the weight of the row is
less than that of the column), taking the part of degree `0` (the entries where these two weights
are equal) is multiplicative. -/
lemma degreeZeroPart_mul [Fintype ι'] {A : Matrix ι'' ι' R} {B : Matrix ι' ι R}
    (hA : HasDegreeGe w'' w' 0 A) (hB : HasDegreeGe w' w 0 B) :
    degreeZeroPart w'' w (A * B) = degreeZeroPart w'' w' A * degreeZeroPart w' w B := by
  ext i k
  -- A nonzero term has `w k ≤ w' l ≤ w'' i`, so `w'' i = w k` forces equality throughout.
  have h_term (l : ι') :
      (if w'' i = w k then A i l * B l k else 0) =
        degreeZeroPart w'' w' A i l * degreeZeroPart w' w B l k := by
    grind [HasDegreeGe, degreeZeroPart_apply]
  simp [degreeZeroPart_apply (A * B), mul_apply, ← h_term]

/-- If all entries of `A` lie in the subring `O`, then so do those of its part of degree `0`. -/
lemma IsIntMatrix.degreeZeroPart {O : Subring R} {A : Matrix ι' ι R} (hA : IsIntMatrix O A) :
    IsIntMatrix O (degreeZeroPart w' w A) :=
  fun i k ↦ by simp [degreeZeroPart_apply, ite_mem, hA i k]

variable [StarRing R]

/-- If `A` raises weights by at least `d`, from `w` on the columns to `w'` on the rows, then `Aᴴ`
does so from `-w'` on the columns to `-w` on the rows. -/
lemma HasDegreeGe.conjTranspose {d : ℤ} {A : Matrix ι' ι R} (hA : HasDegreeGe w' w d A) :
    HasDegreeGe (-w) (-w') d Aᴴ := by
  grind [HasDegreeGe, conjTranspose_apply, star_zero, Pi.neg_apply]

/-- Taking the part of degree `0` commutes with the conjugate transpose, the weights of rows and
columns being negated and swapped. -/
lemma degreeZeroPart_conjTranspose (A : Matrix ι' ι R) :
    degreeZeroPart (-w) (-w') Aᴴ = (degreeZeroPart w' w A)ᴴ := by
  ext i k
  simp [degreeZeroPart, apply_ite star, eq_comm]

end DegreeZeroPart

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [DecidableEq X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-- Distinct columns of an element of `GL(Ô)` form a primitive matrix: one with integral entries
and an integral left inverse. -/
lemma isPrimitiveMatrix_submatrix_of_mem_intGL {κ : Type} [DecidableEq κ] {a : GL ι (𝔸f E)}
    (ha : a ∈ intGL ι (Ô E)) {p : κ → ι} (hp : Function.Injective p) :
    IsPrimitiveMatrix (Ô E) (a.val.submatrix id p) := by
  refine ⟨fun i j ↦ ha.isIntMatrix i (p j), a⁻¹.val.submatrix p id,
    fun i j ↦ ha.isIntMatrix_inv (p i) j, ?_⟩
  rw [← submatrix_mul a⁻¹.val a.val p id p Function.bijective_id, a.inv_mul, submatrix_one p hp]

/-- For the orthonormal frame `g = V.xFin * x` (`V.xFin` is a fixed finite adelic frame with
`V.xFinᴴ * V.J * V.xFin = 1`) of the lattice of a point `x` of the finite adelic unitary group, the
matrix `g * gᴴ` is the image in the finite adeles of the inverse of the Gram matrix `V.J` of `V`. -/
lemma Space.frame_mul_conjTranspose (x : Gf E ι) :
    (V.xFin * x.val).val * (V.xFin * x.val).valᴴ = V.J⁻¹.map (algebraMap E (𝔸f E)) := by
  set g : GL ι (𝔸f E) := V.xFin * x.val
  set J : Matrix ι ι (𝔸f E) := V.J.map (algebraMap E (𝔸f E))
  have hJ'_J : V.J⁻¹.map (algebraMap E (𝔸f E)) * J = 1 := by
    simp [J, ← Matrix.map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 V.isUnit_J)]
  have h_left : g.val * g.valᴴ * J = 1 := by
    simp [show J = g⁻¹.valᴴ * g⁻¹.val from (Space.gram_frame_inv x).symm, mul_assoc,
      ← mul_assoc g.valᴴ, ← conjTranspose_mul]
  exact left_inv_eq_left_inv h_left hJ'_J

/-- Let `E` be a CM field with a primitive root of unity of order 5040, and let `k` lie in
`GL(Ô)` (invertible over the integral finite adeles), with Gram matrix `G = kᴴ * k`. Suppose that
`G i j = 0` for `w i + w j > 0` and `G⁻¹ i j = 0` for `w i + w j < 0`. Then a change of basis `n` in
`GL(Ô)`, with `n - 1` raising the weights `w`, carries `G` to its part on the entries with
`w i + w j = 0`. -/
lemma exists_gram_eq_degreeZeroPart [HasPrimitiveRoot5040 E] {w : ι → ℤ} {k : GL ι (𝔸f E)}
    (hk : k ∈ intGL ι (Ô E)) (hG_deg : HasDegreeGe (-w) w 0 (k.valᴴ * k.val))
    (hG'_deg : HasDegreeGe w (-w) 0 (k⁻¹.val * k⁻¹.valᴴ)) :
    ∃ n ∈ intGL ι (Ô E),
      HasDegreeGe w w 1 (n.val - 1) ∧
      n.valᴴ * (k.valᴴ * k.val) * n.val = degreeZeroPart (-w) w (k.valᴴ * k.val) := by
  -- The part `G₀` is unimodular, so it has an orthonormal basis `m`. The forms `G` and `G₀` agree
  -- on the basis vectors of weight at least `0`, so Witt's theorem gives an `n` that fixes them.
  set G : Matrix ι ι (𝔸f E) := k.valᴴ * k.val
  set G' : Matrix ι ι (𝔸f E) := k⁻¹.val * k⁻¹.valᴴ
  set G₀ : Matrix ι ι (𝔸f E) := degreeZeroPart (-w) w G
  have hk_gram : k⁻¹.valᴴ * G * k⁻¹.val = 1 := gram_inv_of_gram_eq (by rw [mul_one])
  have h_inv : G' * G = 1 := by rw [mul_assoc, mul_eq_one_comm, hk_gram]
  have h_agree {i j : ι} (h_le : 0 ≤ w i + w j) : G₀ i j = G i j := by
    grind [degreeZeroPart_apply, hG_deg i j, Pi.neg_apply]
  have hG₀_herm : G₀ᴴ = G₀ := by
    rw [← degreeZeroPart_conjTranspose, neg_neg, conjTranspose_mul, conjTranspose_conjTranspose]
  have hG₀_inv : degreeZeroPart w (-w) G' * G₀ = 1 := by
    rw [← degreeZeroPart_mul hG'_deg hG_deg, h_inv, degreeZeroPart_one]
  have hG₀_prim : IsPrimitiveMatrix (Ô E) G₀ :=
    ⟨(hk.isIntMatrix.conjTranspose.mul hk.isIntMatrix).degreeZeroPart, _,
      (hk.isIntMatrix_inv.mul hk.isIntMatrix_inv.conjTranspose).degreeZeroPart, hG₀_inv⟩
  obtain ⟨m, hm, hm_gram⟩ := exists_orthonormal_Ô ⟨hG₀_herm, isPrimitiveMatrix_iff.1 hG₀_prim⟩
  have hG₀ : m⁻¹.valᴴ * 1 * m⁻¹.val = G₀ := gram_inv_of_gram_eq hm_gram
  let p : {i : ι // 0 ≤ w i} → ι := Subtype.val
  obtain ⟨κ, hκ, hκ_col⟩ : ∃ κ ∈ stdLevel E ι,
      κ.val.val * m⁻¹.val.submatrix id p = k.val.submatrix id p := by
    have h_cols (i j : {i : ι // 0 ≤ w i}) :
        (m⁻¹.valᴴ * m⁻¹.val) (p i) (p j) = G (p i) (p j) := by
      rw [← h_agree (add_nonneg i.property j.property), ← hG₀, mul_one]
    exact witt_Ô (isPrimitiveMatrix_submatrix_of_mem_intGL (inv_mem hm) Subtype.val_injective)
      (isPrimitiveMatrix_submatrix_of_mem_intGL hk Subtype.val_injective) (ext h_cols)
  let n : GL ι (𝔸f E) := k⁻¹ * (κ.val * m⁻¹)
  have hκ_gram : κ.val.valᴴ * 1 * κ.val.val = 1 := κ.property
  have hn_gram : n.valᴴ * G * n.val = G₀ :=
    gram_mul_of_gram_eq hk_gram (gram_mul_of_gram_eq hκ_gram hG₀)
  have hn_col (i : ι) {j : ι} (hj : 0 ≤ w j) : n.val i j = (1 : Matrix ι ι (𝔸f E)) i j :=
    calc n.val i j = (k⁻¹.val * (κ.val.val * m⁻¹.val.submatrix id p)) i ⟨j, hj⟩ := rfl
      _ = (k⁻¹.val * k.val.submatrix id p) i ⟨j, hj⟩ := by rw [hκ_col]
      _ = (k⁻¹.val * k.val) i j := rfl
      _ = (1 : Matrix ι ι (𝔸f E)) i j := by rw [k.inv_mul]
  refine ⟨n, mul_mem (inv_mem hk) (mul_mem hκ (inv_mem hm)), fun i j h_lt ↦ ?_, hn_gram⟩
  obtain hj | hj := le_or_gt 0 (w j)
  · simp [hn_col i hj]
  -- The rows of `G * n` of weight at least `0` are those of `G₀`.
  have h_row {a : ι} (ha : 0 ≤ w a) : (G * n.val) a j = G₀ a j :=
    calc (G * n.val) a j = (n.valᴴ * (G * n.val)) a j := by
          simp [mul_apply (M := n.valᴴ), hn_col _ ha, one_apply, apply_ite star]
      _ = G₀ a j := by rw [← mul_assoc, hn_gram]
  rw [show n.val - 1 = G' * (G * n.val - G) by rw [mul_sub, ← mul_assoc, h_inv, one_mul], mul_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  obtain ha | ha := lt_or_ge (w i) (-w a)
  · rw [hG'_deg i a (by simpa using ha), zero_mul]
  · simp [h_row (show 0 ≤ w a by lia), h_agree (show 0 ≤ w a + w j by lia)]

namespace Grading

/-- Hermite form for the flag of the grades: for an invertible adelic matrix `Z`, the `Ô`-lattice
spanned by its columns has a basis `b` (so `Z⁻¹ * b ∈ GL(Ô)`) such that `b` and `b⁻¹` do not lower
the grades of the grading `Y`. -/
lemma exists_basis_hasDegreeGe (Z : GL ι (𝔸f E)) :
    ∃ b : GL ι (𝔸f E),
      Z⁻¹ * b ∈ intGL ι (Ô E) ∧
      HasDegreeGe Y.gradeOf Y.gradeOf 0 b.val ∧
      HasDegreeGe Y.gradeOf Y.gradeOf 0 b⁻¹.val := by
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ i : ι, Y.gradeOf i ≤ B := Finite.exists_le _
  -- Grades decrease as `wt` increases, so block triangular means not lowering grades.
  let wt (i : ι) : ℕ := (B - Y.gradeOf i).toNat
  have h_deg {A : Matrix ι ι (𝔸f E)} (hA : A.BlockTriangular wt) :
      HasDegreeGe Y.gradeOf Y.gradeOf 0 A :=
    fun i k h_lt ↦ hA (show wt k < wt i by grind [hB k])
  obtain ⟨b, h_tri, h_prim⟩ : ∃ b : GL ι (𝔸f E),
      b.val.BlockTriangular wt ∧ IsPrimitiveMatrix (Ô E) (Z⁻¹.val * b.val) :=
    isValuationPair_Ô.exists_isPrimitiveMatrix_mul (X := Z⁻¹.val) ⟨Z, Z.mul_inv⟩ wt
  have h_mem : Z⁻¹ * b ∈ intGL ι (Ô E) := by
    simpa only [isPrimitiveMatrix_iff, ← Units.val_mul, Units.val_inj, exists_eq_right] using h_prim
  exact ⟨b, h_mem, h_deg h_tri, h_deg ((parabolic wt).inv_mem h_tri)⟩

/-- The matrix `gradedGram Y.indexEquiv M`, the standard Gram matrix for the indexing of `Y` with
any constant `M`, has row `i` zero outside column `Y.stringReversal i`, so it pairs grade `d` only
with grade `-d`; this is stated for its image in the finite adeles. -/
lemma map_gradedGram_apply_eq_zero [Fintype X]
    (M : E) {i k : ι} (h_ne : -Y.gradeOf i ≠ Y.gradeOf k) :
    (gradedGram Y.indexEquiv M).map (algebraMap E (𝔸f E)) i k = 0 := by
  -- Row `i` of a graded Gram matrix vanishes outside column `Y.stringReversal i`.
  simpa [show Y.stringReversal i ≠ k by grind [Y.gradeOf_stringReversal i]] using
    Y.map_gradedGram_mul_apply (M := M) (algebraMap E (𝔸f E)) 1 i k

/-- For a finite point `x` of `V`, let `b` be a basis of the lattice `V.lattice x` (that is, `b`
differs from `V.xFin * x` by an element of `GL(Ô)`) such that `b` and `b⁻¹` do not lower the grades
of the grading `Y`. Then for some `n` in `GL(Ô)`, with `n - 1` raising grades, the basis `b * n` has
the same Gram matrix for the form `V.J` as the part of degree `0` of `b`. Here `E` is a CM field
containing a primitive root of unity of order `5040`. -/
lemma exists_gram_mul_eq_gram_degreeZeroPart [Fintype X]
    [HasPrimitiveRoot5040 E] {x : Gf E ι} {b : GL ι (𝔸f E)}
    (hb_int : (V.xFin * x.val)⁻¹ * b ∈ intGL ι (Ô E))
    (hb_deg : HasDegreeGe Y.gradeOf Y.gradeOf 0 b.val)
    (hb_inv_deg : HasDegreeGe Y.gradeOf Y.gradeOf 0 b⁻¹.val) :
    ∃ n ∈ intGL ι (Ô E),
      HasDegreeGe Y.gradeOf Y.gradeOf 1 (n.val - 1) ∧
      (b.val * n.val)ᴴ * V.J.map (algebraMap E (𝔸f E)) * (b.val * n.val) =
        (degreeZeroPart Y.gradeOf Y.gradeOf b.val)ᴴ * V.J.map (algebraMap E (𝔸f E)) *
          degreeZeroPart Y.gradeOf Y.gradeOf b.val := by
  set w : ι → ℤ := Y.gradeOf
  set J : Matrix ι ι (𝔸f E) := V.J.map (algebraMap E (𝔸f E))
  let J' : Matrix ι ι (𝔸f E) := V.J⁻¹.map (algebraMap E (𝔸f E))
  -- The form and its inverse pair grade `d` only with grade `-d`.
  have hJ_zero {i k : ι} (h_ne : -w i ≠ w k) : J i k = 0 := by
    simpa only [J, Y.gram_eq] using Y.map_gradedGram_apply_eq_zero N h_ne
  have hJ'_deg : HasDegreeGe w (-w) 0 J' := fun i k h_lt ↦ by
    simp only [J', Y.J_inv_eq_gradedGram]
    exact Y.map_gradedGram_apply_eq_zero N⁻¹ (by grind [Pi.neg_apply])
  have hJ_deg : HasDegreeGe (-w) w 0 J := fun i k h_lt ↦ hJ_zero (by grind [Pi.neg_apply])
  have hJ_part : degreeZeroPart (-w) w J = J :=
    Matrix.ext fun i k ↦ by grind [degreeZeroPart_apply, Pi.neg_apply]
  -- The matrix `k` of `b` in the orthonormal frame `g` of the lattice lies in `GL(Ô)`.
  set g : GL ι (𝔸f E) := V.xFin * x.val
  set k : GL ι (𝔸f E) := g⁻¹ * b
  have h_gram : k.valᴴ * k.val = b.valᴴ * J * b.val := by
    simp [k, g, J, ← Space.gram_frame_inv x, mul_assoc]
  have h_gram_inv : k⁻¹.val * k⁻¹.valᴴ = b⁻¹.val * J' * b⁻¹.valᴴ := by
    simp [k, g, J', ← Space.frame_mul_conjTranspose x, mul_assoc]
  have hbJ_deg : HasDegreeGe (-w) w 0 (b.valᴴ * J) :=
    hb_deg.conjTranspose.mul hJ_deg (zero_add 0).ge
  have hG_deg : HasDegreeGe (-w) w 0 (k.valᴴ * k.val) := by
    simpa only [h_gram] using hbJ_deg.mul hb_deg (zero_add 0).ge
  have hG'_deg : HasDegreeGe w (-w) 0 (k⁻¹.val * k⁻¹.valᴴ) := by
    simpa only [h_gram_inv] using
      (hb_inv_deg.mul hJ'_deg (zero_add 0).ge).mul hb_inv_deg.conjTranspose (zero_add 0).ge
  obtain ⟨n, hn_int, hn_deg, hn⟩ := exists_gram_eq_degreeZeroPart hb_int hG_deg hG'_deg
  refine ⟨n, hn_int, hn_deg, ?_⟩
  rw [gram_mul, ← h_gram, hn, h_gram, degreeZeroPart_mul hbJ_deg hb_deg,
    degreeZeroPart_mul hb_deg.conjTranspose hJ_deg, degreeZeroPart_conjTranspose, hJ_part]

end Grading

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.StringPowers
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The string of a graded space as the powers `𝔢 ^ i`

The orthogonal complement of `X` in a graded space with a string of `s` vectors behaves like
`E[𝔢] / (𝔢 ^ s)`: the vector called `𝔢 ^ i` is `New.Grading.stringPower`, a multiple of the string
vector with number `i`. That vector has grade `s - 1 - 2 * i`.

* `New.Grading.shift_mulVec_stringPower`: `New.Grading.shift` is the multiplication by `𝔢`.
* `New.Grading.form_stringPower`: `𝔢 ^ i` and `𝔢 ^ l` pair to `-N` if `i + l = s - 1`, else to `0`.
* `New.Grading.middlePower`, `New.Grading.form_middlePower`: for odd `s` the power of `𝔢` of
  grade `0` is the vector `z_N`, of norm `-N`.
* `New.Grading.stringMap_mulVec_stringPower`: the map `New.Grading.stringMap` between neighbouring
  spaces is the projection `E[𝔢] / (𝔢 ^ s) → E[𝔢] / (𝔢 ^ (s - 1))`.
* `New.Grading.exists_stringSum_eq`, `New.Grading.stringMapFin_stringSum`: over the finite adeles
  the `𝔢 ^ i` span the complement of `X` (the vectors fixed by the projection
  `New.Grading.stringProj` to the span of the string vectors), and `New.Grading.stringMapFin`
  keeps the coordinates in `𝔢 ^ i` for `i < s - 1`.

Notions from other files:
* `New.Space E ι ε`: a hermitian matrix `V.J` over `E`, indexed by `ι`, with an adelic point;
* `New.Grading V N X s`: an identification `X ⊕ Fin s ≃ ι` under which string vector `i` pairs only
  with string vector `s - 1 - i`, to `1` (to `-N` in the middle), a constant `c = star c ≠ 0`, and
  the fact `N = star N ≠ 0`;
* `New.Grading.shift`: the matrix, with entries in `E` seen as adeles by the diagonal embedding
  `toAdele`, that kills `X` and the last string vector and raises the number of any other string
  vector by one, up to a factor;
* `New.Grading.stringMap`, `New.Grading.stringMapFin`: the map that kills `X` and the string vector
  `s - 1` and keeps the number of any other string vector, up to a factor, and its part at the
  finite adeles;
-/

open _root_.GRHReadable.Matrix _root_.Matrix

noncomputable section

namespace New.Grading

variable {E X X' ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [DecidableEq X] [DecidableEq X']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s)

/-- The coefficient of `𝔢 ^ i` at the string vector `i`: a power of the constant `c` of the grading,
times `-N` if that vector has negative grade, that is if `s ≤ 2 * i`. -/
def powerCoeff (i : ℕ) : E :=
  if 2 * i < s then Y.genericConst.val ^ (i - s / 2 : ℤ) else -N * Y.genericConst.val ^
    (i - (s - 1) / 2 : ℤ)

/-- The vector `𝔢 ^ i` of the complement `E[𝔢] / (𝔢 ^ s)` of `X`: the multiple `Y.powerCoeff i` of
the string vector `i`, and `0` for `s ≤ i`. -/
def stringPower (i : ℕ) (k : ι) : E :=
  (Y.indexEquiv.symm k).elim 0 fun b : Fin s ↦ if b.val = i then Y.powerCoeff i else 0

/-- For a grading `Y` whose string has length `s`, the vector `𝔢 ^ i` is `Y.powerCoeff i` times the
`i`-th string vector. If that vector has nonnegative grade `s − 1 − 2i` (`2 * i < s`), this
coefficient is `c ^ n` for `n = i - s / 2`, where `c` is the constant `Y.genericConst`. -/
lemma powerCoeff_of_lt {i : ℕ} {n : ℤ} (hi : 2 * i < s) (hn : n = i - s / 2) :
    Y.powerCoeff i = Y.genericConst.val ^ n := by
  rw [powerCoeff, ite_eq_left hi, hn]

/-- In negative grade (`s ≤ 2 * i`) the coefficient of `𝔢 ^ i` is `-N * c ^ n` for
`n = i - (s - 1) / 2`. -/
lemma powerCoeff_of_le {i : ℕ} {n : ℤ} (hi : s ≤ 2 * i) (hn : n = i - (s - 1) / 2) :
    Y.powerCoeff i = -N * Y.genericConst.val ^ n := by
  rw [powerCoeff, ite_eq_right hi.not_gt, hn]

/-- The coefficient `Y.powerCoeff i` of `𝔢 ^ i` is nonzero, as `c` and `N` are. -/
lemma powerCoeff_ne_zero (i : ℕ) : Y.powerCoeff i ≠ 0 := by
  simp [powerCoeff, ite_eq_iff, zpow_ne_zero _ Y.genericConst.property.left,
    Y.N_ne_zero_and_star_eq.left]

/-- For `i < s` the vector `𝔢 ^ i` is supported at the string index `i`. -/
lemma stringPower_eq_single (i : Fin s) :
    Y.stringPower i = Pi.single (Y.indexEquiv (.inr i)) (Y.powerCoeff i) := by
  funext k
  obtain ⟨a | b, rfl⟩ := Y.indexEquiv.surjective k <;>
    simp [stringPower, Pi.single_apply, Fin.ext_iff]

lemma stringPower_eq_zero {i : ℕ} (hi : s ≤ i) : Y.stringPower i = 0 := by
  funext k
  obtain ⟨a | b, rfl⟩ := Y.indexEquiv.surjective k
  · simp [stringPower]
  · simp [stringPower, show b.val ≠ i by omega]

/-- For gradings `Y` and `Y'` of string lengths `s` and `s - 1` with the same constant `c`, the
factor of `Y.stringMap Y'` at the string vector `i` (the two `if`s below) times the coefficient of
`𝔢 ^ i` in `Y` is its coefficient in `Y'`. -/
lemma stringMap_factor_mul_powerCoeff (Y' : Grading V' N X' (s - 1))
    (hc : Y'.genericConst = Y.genericConst) (i : ℕ) :
    (if Odd s ↔ 2 * i + 1 < s then 1 else Y.genericConst.val) * (if 2 * i + 1 = s then -N else 1) *
      Y.powerCoeff i = Y'.powerCoeff i := by
  have hc_ne : Y.genericConst.val ≠ 0 := Y.genericConst.property.left
  -- The exponent of `c` in the factor.
  set e : ℤ := if s % 2 = 1 ↔ 2 * i + 1 < s then 0 else 1
  have h_factor : (if Odd s ↔ 2 * i + 1 < s then 1 else Y.genericConst.val) = Y.genericConst.val ^
    e := by
    simp [e, Nat.odd_iff]
  rw [h_factor]
  have h_nonneg (hi : 2 * i < s) : Y.powerCoeff i = Y.genericConst.val ^ (i - s / 2 : ℤ) :=
    Y.powerCoeff_of_lt hi rfl
  -- The grade of `𝔢 ^ i` is positive, `0` or negative.
  obtain h | h | h := lt_trichotomy (2 * i + 1) s
  · have h_right : Y'.powerCoeff i = Y'.genericConst.val ^ (e + (i - s / 2) : ℤ) :=
      Y'.powerCoeff_of_lt (by omega) (by omega)
    rw [ite_eq_right h.ne, mul_one, h_nonneg (by omega), h_right, hc, zpow_add₀ hc_ne]
  · have h_right : Y'.powerCoeff i = -N * Y'.genericConst.val ^ (e + (i - s / 2) : ℤ) :=
      Y'.powerCoeff_of_le (by omega) (by omega)
    rw [ite_eq_left h, h_nonneg (by omega), h_right, hc, zpow_add₀ hc_ne]
    ring
  · have h_left : Y.powerCoeff i = -N * Y.genericConst.val ^ (i - (s - 1) / 2 : ℤ) :=
      Y.powerCoeff_of_le (by omega) rfl
    have h_right : Y'.powerCoeff i = -N * Y'.genericConst.val ^ (e + (i - (s - 1) / 2) : ℤ) :=
      Y'.powerCoeff_of_le (by omega) (by omega)
    rw [ite_eq_right h.ne', h_left, h_right, hc, zpow_add₀ hc_ne]
    ring

/-- Let `Y'` be a grading of a second space `V'` with the same `N` and string length `s - 1`. Assume
`Y'` carries the same constant `c` as `Y`, where `c = c̄ ≠ 0` is the element of `E` that each
grading carries for the generic character. Then for `i < s` the matrix `Y.stringMap Y'` sends
`Y.stringPower i` (the vector `𝔢 ^ i` of `V`, seen over the adeles by the diagonal embedding
`toAdele`) to `Y'.stringPower i` (the vector `𝔢 ^ i` of `V'`), which is `0` for `i = s - 1`. -/
lemma stringMap_mulVec_stringPower (Y' : Grading V' N X' (s - 1))
    (hc : Y'.genericConst = Y.genericConst) (i : Fin s) :
    Y.stringMap Y' *ᵥ toAdele ∘ Y.stringPower i = toAdele ∘ Y'.stringPower i := by
  funext k
  rw [stringMap, ← RingHom.map_mulVec, stringPower_eq_single, mulVec_single]
  obtain ⟨a | b, rfl⟩ := Y'.indexEquiv.surjective k
  · simp [stringPower]
  · -- At the string index `b` both sides are `Y'.powerCoeff i` if `b = i`, else `0`.
    by_cases hb : b.val = i <;>
      simp [stringPower, hb, ← Y.stringMap_factor_mul_powerCoeff Y' hc i]

/-- The vector `∑ i < s, t i • 𝔢 ^ i` over the finite adeles, with coefficients `t`. -/
def stringSum (t : ℕ → 𝔸f E) : ι → 𝔸f E :=
  ∑ i ∈ Finset.range s, t i • algebraMap E (𝔸f E) ∘ Y.stringPower i

variable {Y}

/-- At the string index `b` the sum `∑ t i • 𝔢 ^ i` has the entry `Y.powerCoeff b * t b`. -/
lemma stringSum_apply_inr (t : ℕ → 𝔸f E) (b : Fin s) :
    Y.stringSum t (Y.indexEquiv (.inr b)) = algebraMap E (𝔸f E) (Y.powerCoeff b) * t b := by
  simp [stringSum, stringPower, apply_ite (algebraMap E (𝔸f E)), mul_comm]

/-- For gradings with the same constant `c`, the map `Y.stringMapFin Y'`, the finite part of
`Y.stringMap Y'`, sends `𝔢 ^ i` to `𝔢 ^ i`. -/
lemma stringMapFin_stringPower {Y' : Grading V' N X' (s - 1)}
    (hc : Y'.genericConst = Y.genericConst) (i : Fin s) :
    Y.stringMapFin Y' (algebraMap E (𝔸f E) ∘ Y.stringPower i) =
      algebraMap E (𝔸f E) ∘ Y'.stringPower i := by
  funext k
  have h_adele : (Y.stringMap Y' *ᵥ toAdele ∘ Y.stringPower i) k = toAdele (Y'.stringPower i k) :=
    congrFun (Y.stringMap_mulVec_stringPower Y' hc i) k
  -- Take the finite component.
  simpa [stringMapFin, mulVec, dotProduct, Prod.snd_sum, toAdele] using congrArg Prod.snd h_adele

/-- For gradings `Y` and `Y'` of string lengths `s` and `s - 1` with the same constant `c`, the map
`Y.stringMapFin Y'`, the finite part of `Y.stringMap Y'`, acts on the sums `∑ t i • 𝔢 ^ i` as the
projection `E[𝔢] / (𝔢 ^ s) → E[𝔢] / (𝔢 ^ (s - 1))`: it keeps `t i` for `i < s - 1`. -/
lemma stringMapFin_stringSum {Y' : Grading V' N X' (s - 1)} (hc : Y'.genericConst = Y.genericConst)
    (t : ℕ → 𝔸f E) :
    Y.stringMapFin Y' (Y.stringSum t) = Y'.stringSum t := by
  calc Y.stringMapFin Y' (Y.stringSum t)
    _ = ∑ i ∈ Finset.range s, t i • algebraMap E (𝔸f E) ∘ Y'.stringPower i := by
      rw [stringSum, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [map_smul, stringMapFin_stringPower hc ⟨i, Finset.mem_range.1 hi⟩]
    _ = Y'.stringSum t := by
      -- The term for `i = s - 1` vanishes in `Y'`.
      refine (Finset.sum_subset (by simp) fun i _ hi ↦ ?_).symm
      simp [Y'.stringPower_eq_zero (show s - 1 ≤ i by simpa using hi)]

end New.Grading

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.BesselLevelStructure
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IsHermitianUnit end GRHReadable.New.Floors.IsHermitianUnit
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel data: level subgroup, Eichler maps and strong approximation for the unipotent group

The file works with filling data `S : New.Filling E 𝔰` and the unitary group `S.G` of the form
`T.splitGram`, where `T` is the middle Gram matrix, at rational points, finite adeles and
archimedean points. The middle space is X₀ ⊕ E z, with X₀ spanned by the basis vectors indexed by
`κ`. Write 𝖴 for the Bessel unipotent group `New.Shape.Form.besselU`. Write H for
`New.Shape.Form.besselH`, the unitary group U(X₀), acting only on the basis vectors indexed by `κ`.
Write `New.Shape.Form.besselS` for the group they generate. Write σ = `New.simpleRootSum` for the
sum of the entries just above the diagonal on the frame. The level is `S.M = p₀ p₁` with
`pᵢ = S.levelPrime i`, and `S.chosenPlaces i` are the chosen places of norm `pᵢ`. K(M) is
`S.principalLevel`. For a class c, h_c = `S.classRep c` is its representative in H. For classes c,
d, `S.translateByClassReps c d γ` is h_c⁻¹ γ h_d, and `S.termsOver c s d` is the set of rational γ
with `S.translateByClassReps c d γ` integral of reduction s.

## Main definitions and results

* `New.Filling.besselFn_adelicToInf_mul_eq_prod_wave_smul`, `New.Filling.besselFn_ratToInf_mul`: how
  the Bessel function `New.Filling.besselFn` transforms under left translation by `𝖴`.
* `New.exists_mem_besselU_eq_eichlerMap`: for a hermitian invertible form, if x is a combination of
  the frame vectors of index below a and v is orthogonal to these vectors, then the Eichler map
  along x and v, with ς = τ h(v, v), lies in the unipotent group `New.Shape.Form.besselU`; the lemma
  also computes its `New.simpleRootSum`.
* `New.besselU_dense`, `New.Filling.exists_besselU_approx`: strong approximation for 𝖴.
* `New.Filling.mem_reducedImage_besselU_iff_exists_termsOver`,
  `New.Filling.prod_wave_eq_star_unipotentChar`: the rational points of 𝖴 that are integral for a
  class map onto the reduction of the integral points of 𝖴(𝔸_f), and on them the character at
  infinity is the conjugate of the finite character at an integral point with the same reduction.
* `New.Filling.exists_besselS_mem_termsOver`: each reduction `s` of an integral element of
  `New.Shape.Form.besselS` is reached from each class c by a rational element of
  `New.Shape.Form.besselS`.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.Filling.selfDualChar`: The additive character x ↦ ψ_f(−x/ϖ) of the finite adeles.
* `New.Filling.IsAdmissible`: The standing hypotheses on the data: among them, `sourceLevel` is the
  preimage of K(M), `reduction` is onto, and some size inequalities hold.
* `S.GFin`: The finite adelic points of the unitary group in the lattice basis.
* `New.Filling.unipotentChar`: The value of the additive character `S.selfDualChar` at M⁻¹ σ(u),
  where σ(u) = `New.simpleRootSum u` sums the entries of u at the simple roots.

## Relation to the literature

See `Lib.DiscreteSeries.Bruhat.FloorGroups` for sources.
-/

noncomputable section

/-!
## Bessel groups at rational, finite adelic and archimedean points

* `New.Filling.termsOver.mul`, `New.Filling.termsOver.inv`: the sets `New.Filling.termsOver` compose
  like a groupoid.
* `New.Filling.prod_wave_simpleRootSum_adelicToInf`, `New.Filling.prod_wave_simpleRootSum_ratToInf`:
  the character of `𝖴` at infinity in terms of the finite character.
-/

/-!
## Unimodularity of the lattice form and Eichler maps in 𝖴

Matrix computations for the form `T.splitGram` of `ϱ` hyperbolic planes and a middle space with Gram
matrix `T`, over a commutative ring with involution.

The basis is `e₁, …, e_ϱ`, a basis of the middle space ending in `z`, and `e*₁, …, e*_ϱ`. The frame
is `f = (e₁, …, e_ϱ, z)`, and `h(x, y)` is `xᴴ J y`.
-/

/-!
## The idele M, the self-dual character and the level subgroup K(M)

The global data `S` are translated into the terms of the abstract local theory over the pair
`Ô E ⊆ 𝔸f E` of integral and all finite adeles.
-/

/-!
## Strong approximation for 𝖴, rational terms of given reduction, and freeness

* `New.Filling.unipotentChar_eq_of_mem_principalLevel`,
  `New.Filling.exists_rat_approx_unipotentChar_eq`: approximation keeps the character
  `S.unipotentChar`.
-/

section UnipotentApproximation

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.TraceOne _root_.Fact _root_.GRHReadable.New.Floors.IsHermitianUnit _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.RingHom _root_.RingHom

namespace New.Filling

variable {𝔰 : Shape} {E : Type} [Field E] [CMType E] {S : Filling E 𝔰}

/-- Strong approximation for the unipotent group 𝖴 = `besselU` of block upper unitriangular
isometries. `K(M) = S.principalLevel` is the group of integral points of `S.GFin` that are congruent
to `1` modulo `M`. For `x ∈ 𝖴(𝔸_f)` and any `y` in `S.GFin`, some rational `u ∈ 𝖴` has `y⁻¹ x⁻¹ u y`
in `K(M)`. -/
lemma exists_besselU_approx {x : S.GFin} (hx : x ∈ besselU) (y : S.GFin) :
    ∃ u : S.G E, u ∈ besselU ∧ y⁻¹ * (x⁻¹ * S.ratToFin u) * y ∈ S.principalLevel := by
  -- In rational coordinates `x` lies in the closure of the rational points of `besselU`, and `V` is
  -- an open neighbourhood of it.
  let f (z : S.G (𝔸f E)) : S.GFin := y⁻¹ * (x⁻¹ * S.toLatticeBasis z) * y
  let V : Set (S.G (𝔸f E)) := f ⁻¹' S.principalLevel
  have h_open : IsOpen V := by
    refine IsOpen.preimage (f := f) (.subtype_mk ?_ _) ?_
    · simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      fun_prop
    · rw [S.principalLevel_eq_unitaryLevel]
      exact (isOpen_intGL isOpen_Ô).preimage_val.and isOpen_Ô.matrix.preimage_of_continuous
  have hxV : S.toLatticeBasis.symm x ∈ V := by simp [V, f, one_mem]
  have hx_bes : S.toLatticeBasis.symm x ∈ besselU :=
    toLatticeBasis_mem_besselU.1 (by simpa using hx)
  let φ : S.G E →* S.G (𝔸f E) :=
    U.map (algebraMap E (𝔸f E)) (h := S.map_splitGram_ratMiddle E (algebraMap E (𝔸f E)))
  obtain ⟨_, hzV, u, hu, rfl⟩ : (V ∩ besselU.map φ).Nonempty :=
    mem_closure_iff.1 (besselU_dense (S.map_splitGram_ratMiddle E _) hx_bes) V h_open hxV
  have h_map : S.ratToFin u = S.toLatticeBasis (φ u) := by
    apply S.toLatticeBasis.symm.injective
    ext
    simp [φ, ratToFin, adelicToFin, ratToAdelic, U.map]
  exact ⟨u, hu, by simpa [V, f, h_map] using hzV⟩

/-- Let `u`, `v` lie in the unipotent group `besselU` inside the finite adelic unitary group
`S.GFin`. Let `g` be a finite adelic point of U(X₀), the unitary group `U 1` of the identity form on
`𝔰.κ`, and let `h = S.inclHFin g` be its image in `S.GFin`, an element of `New.Shape.Form.besselH`.
If `u⁻¹ h⁻¹ v h` lies in the principal congruence subgroup `S.principalLevel`, then the complex
character `S.unipotentChar` has the same value at `u` and `v`. -/
lemma unipotentChar_eq_of_mem_principalLevel {u v : S.GFin} (hu : u ∈ besselU) (hv : v ∈ besselU)
    (g : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E)))
    (h_mem : u⁻¹ * ((S.inclHFin g)⁻¹ * v * S.inclHFin g) ∈ S.principalLevel) :
    S.unipotentChar v = S.unipotentChar u := by
  set h : S.GFin := S.inclHFin g
  set k : S.GFin := u⁻¹ * (h⁻¹ * v * h) with hk
  obtain ⟨hu_bes, hv_bes⟩ : u ∈ besselS ∧ v ∈ besselS :=
    ⟨mem_partialUnitriangularGroup_of_mem_besselU hu,
      mem_partialUnitriangularGroup_of_mem_besselU hv⟩
  have hh_bes : h ∈ besselS := mem_partialUnitriangularGroup_of_mem_floorGroup
    (inclHFin_mem_besselH g)
  have hk_bes : k ∈ besselS :=
    mul_mem (inv_mem hu_bes) (mul_mem (mul_mem (inv_mem hh_bes) hv_bes) hh_bes)
  -- `simpleRootSum` is additive on `besselS`; apply it to `v h = h u k`.
  have h_add : simpleRootSum v = simpleRootSum u + simpleRootSum k := by
    have h_sum : simpleRootSum (v * h) = simpleRootSum (h * (u * k)) := by simp [hk, mul_assoc]
    simp only [simpleRootSum_mul, hv_bes, hh_bes, hu_bes, hk_bes, mul_mem] at h_sum
    linear_combination h_sum
  -- As `k` is congruent to `1` modulo `S.ideleM`, it does not contribute to the character.
  have h_int : ↑S.ideleM⁻¹ * simpleRootSum k ∈ Ô E :=
    inv_mul_simpleRootSum_mem (S.principalLevel_eq_unitaryLevel.le h_mem)
  simp [unipotentChar, h_add, mul_add, S.selfDualChar.map_add_eq_mul,
    S.selfDualChar_eq_one_of_mem _ h_int]

/-- Let `c`, `d` be classes, that is, double cosets in U(X₀)(E⁺) \ U(X₀)(𝔸_f) / `S.sourceLevel`,
with chosen representatives `h_c = S.classRep c` and `h_d`. Let `S` satisfy the standing hypotheses
`S.IsAdmissible`; they include that `S.sourceLevel` is the preimage in U(X₀)(𝔸_f) of the principal
congruence subgroup `K(M) = S.principalLevel`. Let `γ` be a rational element of the Bessel subgroup
`besselS`. If `S.translateByClassReps c d γ = h_c⁻¹ γ h_d` lies in `K(M)`, then `c = d` and `γ` lies
in `S.classUnipotent c`, the group of rational unipotent `u` with `h_c⁻¹ u h_c ∈ K(M)`. -/
lemma eq_and_mem_classUnipotent_of_besselS [hS : S.IsAdmissible] {c d : S.Classes}
    {γ : (S.ratMiddle E).G} (hγ_bes : γ ∈ besselS)
    (hγ_level : S.translateByClassReps c d γ ∈ S.principalLevel) :
    c = d ∧ γ ∈ S.classUnipotent c := by
  obtain ⟨u, hu, η, rfl⟩ : ∃ u ∈ besselU, ∃ η : U (1 : Matrix 𝔰.κ 𝔰.κ E),
      γ = u * toBesselH 𝔰 (S.N : E) η :=
    exists_besselU_mul_toBesselH hγ_bes S.isUnit_natCast_N
  -- `h_c⁻¹ γ h_d` splits into a part in `besselU` and a part in `besselH`. The second part lies in
  -- `K(M)` too, and relates the representatives of `c` and `d` modulo `S.sourceLevel`.
  have h_split : S.translateByClassReps c d (u * toBesselH 𝔰 (S.N : E) η) =
      S.translateByClassReps c c u * S.inclHFin (c.out⁻¹ * stdEmbFin η * d.out) := by
    simp [translateByClassReps, ratToFin_toBesselH, mul_assoc]
  have h_level : c.out⁻¹ * stdEmbFin η * d.out ∈ S.sourceLevel := by
    rw [h_split, principalLevel_eq_unitaryLevel] at hγ_level
    exact hS.sourceLevel_eq.ge (S.principalLevel_eq_unitaryLevel.ge (mem_unitaryLevel_of_besselU_mul
      (hu.translateByClassReps_mem_besselU c) (inclHFin_mem_besselH _) hγ_level))
  -- The level `S.sourceLevel` is free, so `c = d` and `η = 1`, and `γ` is unipotent.
  have h_free (δ : U (stdSpace E 𝔰.κ).J) (hδ : d.out⁻¹ * stdEmbFin δ * d.out ∈ S.sourceLevel) :
      δ = 1 :=
    (map_eq_one_iff _ out).1 ((S.classAut_eq_bot d.out).le ⟨⟨δ, rfl⟩, hδ⟩)
  obtain ⟨rfl, rfl⟩ : c = d ∧ η = 1 :=
    eq_and_eq_one_of_doubleCoset_rep Quotient.out_eq h_free η h_level
  exact ⟨rfl, by simpa using hu, by simpa [translateByClassReps] using hγ_level⟩

end New.Filling

end UnipotentApproximation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.IntegralAsCosetSum
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrals over a quotient as finite sums over cosets with controlled multiplicity

A finite set of cosets serves as a weighted fundamental domain. For subgroups `S`, `A`, `J` of `H`
and a finite `T ⊆ H ⧸ J`:
* `New.Seesaw.coverMultiplicity`: the number of classes in `S ⧸ (S ⊓ A)` that have a
  representative `r` with `t ∈ r • T` (zero if infinite).
* `New.Seesaw.exists_finset_coverMultiplicity_dvd_pow`: for `H = New.Gf E ι`, levels `J ≤ A` and a
  compact `D` on which the `q ^ n`-th powers of conjugates of `J` fall into `A`, a `T` stable under
  `S ⊓ A` whose multiplicities divide powers of `q` at the points of `T` and at the points with a
  given property that forces their `S`-orbit to meet `D`.
* `New.Grading.exists_integral_eq_sum_over_cut`: if the periods of a function over the Bessel
  subgroup factor over `T` and the multiplicities are non-zero on its support, its integral over the
  quotient of the adelic group `New.G E ε` by the rational points of `New.Grading.besselGroup` is a
  constant times a sum over `T` weighted by the inverse multiplicities.

In these names, a "cut" is such a finite set `T` of cosets.

Notions from other files:
* `New.G E ε = New.GInf E ε × New.Gf E ι`: the adelic unitary group, with its infinite and finite
  parts.
* `New.IsLevel J`: `J` is an open subgroup of the compact open subgroup `New.stdLevel E ι` of
  integral points of `New.Gf E ι`; its index there is `New.stdLevelIndex J`.
* `New.Grading.besselGroup`: the Bessel (Fourier–Jacobi) subgroup of `New.G E ε` attached to a
  grading, with finite part `New.Grading.besselFin` and rational points `New.Grading.ratBessel`.
* `Subgroup.quotMeasure`: the measure on a group that computes integrals over the quotient by a
  subgroup acting on the left; `New.Grading.besselMeasure` is this measure for the quotient of the
  Bessel subgroup by its rational points.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.QuotientGroup _root_.MulAction _root_.GRHReadable.Set _root_.Set _root_.Pointwise _root_.ProbabilityTheory

namespace New.Seesaw

section Group

variable {H : Type*} [Group H] {S A J : Subgroup H} (T : Finset (H ⧸ J))

/-- If the `q ^ n`-th power of every element lies in a subgroup `K` of finite index, then the index
of `K` divides a power of `q`: in the finite quotient by the normal core of `K`, the order of every
element divides `q ^ n`. -/
lemma exists_index_dvd_pow_of_pow_mem {G : Type*} [Group G] {K : Subgroup G} [K.FiniteIndex]
    {q n : ℕ} (h_pow : ∀ g : G, g ^ q ^ n ∈ K) :
    ∃ j : ℕ, K.index ∣ q ^ j := by
  have h_pgroup : IsPGroup q (G ⧸ K.normalCore) := by
    rintro ⟨g⟩
    have h_core : g ^ q ^ n ∈ K.normalCore := fun c ↦ by simpa using h_pow (c * g * c⁻¹)
    exact ⟨n, (eq_one_iff _).mpr h_core⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, K.normalCore.index ∣ q ^ j := isPGroup_iff_card_dvd_pow.mp h_pgroup
  exact ⟨j, (index_dvd_of_le (normalCore_le K)).trans hj⟩

end Group

section Levels

variable {E ι : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]

/-- Let `S`, `A` and `J ≤ A` be subgroups of the finite adelic unitary group `Gf E ι` with `A` a
level, and suppose `(x * u * x⁻¹) ^ q ^ n ∈ A` for all `u ∈ J`. Then the index of `Z ⊓ A` in the
stabiliser `Z` in `S` of the coset `x J` divides a power of `q`. -/
lemma exists_index_stabilizer_dvd_pow {S A J : Subgroup (Gf E ι)} [hA : IsLevel A] (hJA : J ≤ A)
    {x : Gf E ι} {q n : ℕ} (hx : ∀ u ∈ J, (x * u * x⁻¹) ^ q ^ n ∈ A) :
    ∃ j : ℕ, ((A.subgroupOf S).subgroupOf (stabilizer S (x : Gf E ι ⧸ J))).index ∣ q ^ j := by
  set Z : Subgroup S := stabilizer S (x : Gf E ι ⧸ J)
  have h_conj {z : S} (hz : z ∈ Z) : x⁻¹ * z * x ∈ J := by
    have h_coset : (x : Gf E ι ⧸ J) = (z * x : Gf E ι) := (mem_stabilizer_iff.1 hz).symm
    simpa [mul_assoc] using QuotientGroup.eq.1 h_coset
  -- The index is finite: `Z` lies in the compact group `A' = x A x⁻¹` and `A` is open.
  have h_finite : ((A.subgroupOf S).subgroupOf Z).FiniteIndex := by
    set A' : Subgroup (Gf E ι) := MulAut.conj x • A
    have hZ_le : Z ≤ A'.subgroupOf S := by
      intro z hz
      rw [mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simpa using hJA (h_conj hz)
    have hA'_compact : IsCompact (A' : Set (Gf E ι)) := hA.isCompact.smul (ConjAct.toConjAct x)
    have h_relIndex : (A.subgroupOf S).relIndex (A'.subgroupOf S) ≠ 0 :=
      relIndex_comap_ne_zero S.subtype (hA'_compact.relIndex_ne_zero hA.isOpen)
    exact ⟨fun h_zero ↦ h_relIndex (relIndex_eq_zero_of_le_right hZ_le h_zero)⟩
  refine exists_index_dvd_pow_of_pow_mem (n := n) fun ⟨z, hz⟩ ↦ ?_
  have h_pow : (z : Gf E ι) ^ q ^ n ∈ A := by simpa [mul_assoc] using hx _ (h_conj hz)
  simpa [mem_subgroupOf] using h_pow

end Levels

section Bessel

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} {Y : Grading V N X s}

/-- For a product weight `α g.1 * ψ g.2` on `G E ε = GInf E ε × Gf E ι`, the weighted integral of a
product function `a g.1 * b g.2` is the product of the weighted integrals over the two factors. -/
lemma integral_withDensity_mul_eq_mul {α : GInf E ε → ENNReal} (hα : Measurable α)
    {ψ : Gf E ι → NNReal} (hψ : Measurable ψ) (a : GInf E ε → ℂ) (b : Gf E ι → ℂ) :
    ∫ t : G E ε, a t.1 * b t.2 ∂volume.withDensity (fun g : G E ε ↦ α g.1 * ψ g.2) =
      (∫ g : GInf E ε, a g ∂volume.withDensity α) * ∫ g : Gf E ι, ψ g • b g := by
  rw [volume_eq_prod, ← prod_withDensity hα hψ.coe_nnreal_ennreal, integral_prod_mul,
    integral_withDensity_eq_integral_smul hψ]

end Bessel

end New.Seesaw
end GRHReadable
end


