-- Prove2me | Definitions.hex_73.hex_3b.Def_GRHReadableT094
-- name    : GRHReadableT094
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:30:51.459827+00:00
-- url     : https://prove2.me/theorems/733b2a19-1cd2-5939-b4c6-16ded28c0473
-- title:
--   Definitions bundle GRHReadableT094 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 54 declarations of that development: 7 definitions, 1 inductive type or structure, 1 instance, 44 theorems and 1 other declaration. The definitions and types are `GRHReadable.New.Filling.classBasis`, `GRHReadable.New.Filling.idOrInvAdjoint`, `GRHReadable.New.Filling.invAdjoint`, `GRHReadable.New.Filling.reduceAboveM`, `GRHReadable.New.Grading.ratBessel`, `GRHReadable.New.HCParam.HasLargeGap.toL2`, `GRHReadable.New.PrimePadicIso`, `GRHReadable.New.bumpProduct`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.RealConvolution`, `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`, `Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability`, `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`, `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`, `Lib.DiscreteSeries.Rigidity.KernelFixes`, `Lib.Weil.Periods.Grading`, `New.Derivatives.Field.WeilData`, `New.Reduction.Lattices.Heights`, `New.Spanning.Unfolding.BesselLevelStructure`, `New.Spanning.Unfolding.Setup`.
--
--   **Imports.** It imports the bundles `GRHReadableT076`, `GRHReadableT077`, `GRHReadableT078`, `GRHReadableT079` and `GRHReadableT080` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT108`, `GRHReadableT109`, `GRHReadableT110`, `GRHReadableT111`, `GRHReadableT113` and `GRHReadableT114`; the proof of `GRHReadable.New.Filling.sieve`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_33.hex_a3.Def_GRHReadableT076
import Definitions.hex_fb.hex_1a.Def_GRHReadableT077
import Definitions.hex_8b.hex_4a.Def_GRHReadableT078
import Definitions.hex_0c.hex_4d.Def_GRHReadableT079
import Definitions.hex_f6.hex_7f.Def_GRHReadableT080

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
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

variable {ε ε' : n → ℤˣ} {o : n → ℤ} {M X : Type*} [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Under the hypotheses of `New.HCParam.IsKHighest.coef_mul_triangular` (`x` highest of weight
`u`, `c` a coefficient map), the vector `diagChar u b • c h x` depends only on the product `h * b`
of `h` in `U(diag ε)` and an invertible triangular matrix `b`. -/
theorem HCParam.IsKHighest.diagChar_smul_coeffMap_eq (ho : o.Injective) {ρ : GlModule n M}
    {u : n → ℤ} {x : M} {c : USign ε → M →ₗ[ℂ] X} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x)
    (hc : ρ.IsCoeffMap c) {h h' : USign ε} {b b' : Matrix n n ℂ} (hb : IsBorelMatrix o b)
    (hb' : IsBorelMatrix o b') (h_eq : (h' : Matrix n n ℂ) * b' = h * b) :
    diagChar u b' • c h' x = diagChar u b • c h x := by
  -- write `h' = h * t`; then `t = b * b'⁻¹` is triangular
  obtain ⟨t, rfl⟩ : ∃ t : USign ε, h * t = h' := mul_left_surjective h h'
  obtain rfl : t * b' = b := by simpa [mul_assoc] using h_eq
  have ht : IsBorelMatrix o t := by simpa [hb'.2] using hb.mul hb'.inv
  have char_mul : diagChar u (t * b') = diagChar u b' * diagChar u t := by
    simp only [diagChar, ht.mul_apply_diag ho hb', mul_zpow, prod_mul_distrib, mul_comm]
  rw [hx.coef_mul_triangular ho hc h t ht, smul_smul, char_mul]

variable [CompleteSpace X]

/-- Let `o` be injective. For each `τ` let `x τ` be a `K`-highest vector of weight `u τ` in the
`gl n`-module `ρ τ` for the parameter `-o` and signs `ε'`: each `E a a` acts on it by `u τ a`, and
`E a b` kills it when `ε' a = ε' b` and `o a < o b`. Let `c τ` be a continuous coefficient map for
`ρ τ`: the maps `c τ h : M → X` are linear, and `t ↦ c τ (h * exp (t • Y)) v` has derivative
`c τ (h * exp (t • Y)) (ρ τ Y v)` for `Y` in the Lie algebra of `U(diag ε)`. Let `ℓ` be a continuous
multilinear form. Then `h ↦ ℓ fun τ ↦ c τ (h τ) (x τ)` is holomorphic of weight `u`: it extends
analytically to products `h * b` with `b` invertible and triangular for `o` and `h`, `b` block
diagonal for `ε'`, with factor `∏ τ, diagChar (u τ) (b τ)`. -/
theorem HCParam.IsKHighest.isHolOfWeight_coeffMap (ho : o.Injective) {ρ : Φ → GlModule n M}
    {u : Φ → n → ℤ} {x : Φ → M} {c : Φ → USign ε → M →ₗ[ℂ] X}
    (hx : ∀ τ : Φ, (toHCParam ε' (-o)).IsKHighest (ρ τ) (u τ) (x τ))
    (hc : ∀ τ : Φ, (ρ τ).IsCoeffMap (c τ)) (ℓ : ContinuousMultilinearMap ℂ (fun _ : Φ ↦ X) ℂ)
    (hc_cont : ∀ (τ : Φ) (y : M), Continuous fun h : USign ε ↦ c τ h y) :
    IsHolOfWeight ε o u (fun h : Φ → USign ε ↦ ℓ fun τ : Φ ↦ c τ (h τ) (x τ)) ε' := by
  -- Extend `h ↦ c τ h (x τ)` by `extend τ (h * b) = diagChar (u τ) b • c τ h (x τ)`, show that this
  -- is well defined and complex differentiable (in the chart of `exists_borel_chart`), and compose
  -- with `ℓ`. The set `factors y` holds the factorisations of the block diagonal part of `y`.
  let factors (y : Matrix n n ℂ) : Set (USign ε × Matrix n n ℂ) := {(h, b) |
    IsBorelMatrix o b ∧ (↑h ∈ blockDiagAlg ε' ∧ b ∈ blockDiagAlg ε') ∧ blockDiagPart ε' y = h * b}
  have well_defined (τ : Φ) (y : Matrix n n ℂ) :
      ∃ z : X, ∀ p ∈ factors y, diagChar (u τ) p.2 • c τ p.1 (x τ) = z := by
    refine ((factors y).pairwise_eq_iff_exists_eq _).1 ?_
    rintro ⟨h', b'⟩ ⟨hb', -, y_eq'⟩ ⟨h, b⟩ ⟨hb, -, y_eq⟩ -
    exact (hx τ).diagChar_smul_coeffMap_eq ho (hc τ) hb hb' (y_eq'.symm.trans y_eq)
  choose extend extend_eq using well_defined
  -- The chart `Z ↦ exp (v Z) * (1 + Z - v Z)` at `1`, with local inverse `ψ`.
  let v : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε ε' o 0
  obtain ⟨ψ, ⟨ψ_deriv, ψ_one⟩, chart⟩ := exists_borel_chart ε' o v hasStrictFDerivAt_exp_zero
    NormedSpace.exp_zero exp_lowerLiePart_zero_mem_blockDiagAlg lowerMask_lowerLiePart_zero
  -- the real derivative of `ψ` at `1` is the identity, which is complex linear
  have ψ_complex : HasFDerivAt ψ (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) 1 :=
    .of_isLittleO ψ_deriv.isLittleO
  have differentiable (τ : Φ) (y : Matrix n n ℂ) (hy : (factors y).Nonempty) :
      DifferentiableAt ℂ (extend τ) y ∧ ∀ᶠ y' in 𝓝 y, (factors y').Nonempty := by
    obtain ⟨⟨h, b⟩, hb : IsBorelMatrix o b, ⟨h_mem, b_mem⟩, y_eq : blockDiagPart ε' y = h * b⟩ := hy
    -- `shift` takes the block diagonal part of `h⁻¹ * y' * b⁻¹`, so sends `y` to `1`.
    let shift : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
      blockDiagPart ε' ∘L mulLeftRight ℂ (Matrix n n ℂ) (h : Matrix n n ℂ)⁻¹ b⁻¹
    have shift_y : shift y = 1 := by simp [shift, hb.2, y_eq, h_mem, b_mem]
    let unit (Z : Matrix n n ℂ) : USign ε := h * expU ⟨v Z, lowerLiePart_mem_unitaryLie ε ε' o 0 Z⟩
    let tri (Z : Matrix n n ℂ) : Matrix n n ℂ := 1 + (1 - v) Z
    have factor : ∀ᶠ y' in 𝓝 y, IsBorelMatrix o (tri (ψ (shift y'))) ∧
        (unit (ψ (shift y')), tri (ψ (shift y')) * b) ∈ factors y' := by
      filter_upwards [shift.cont.tendsto' y 1 shift_y chart] with y' hy'
      obtain ⟨tri_borel, ⟨exp_mem, tri_mem⟩, shift_eq⟩ := hy' (blockDiagPart_mem _)
      refine ⟨tri_borel, tri_borel.mul hb, ⟨mul_mem h_mem exp_mem, mul_mem tri_mem b_mem⟩, ?_⟩
      simpa [shift, unit, tri, h_mem, b_mem, hb.2, mul_assoc] using
        congrArg (fun z : Matrix n n ℂ ↦ h * z * b) shift_eq
    refine ⟨?_, factor.mono fun y' hy' ↦ Set.nonempty_of_mem hy'.2⟩
    let inChart (Z : Matrix n n ℂ) : X :=
      (diagChar (u τ) (1 + Z) * diagChar (u τ) b) • c τ (unit Z) (x τ)
    have comp_diff : DifferentiableAt ℂ (inChart ∘ ψ) (shift y) := by
      rw [shift_y]
      refine .comp 1 ?_ ψ_complex.differentiableAt
      rw [ψ_one]
      exact .smul (by fun_prop (disch := simp) [diagChar])
        ((hx τ).differentiableAt_coeffMap_expU ho (hc τ) (hc_cont τ) h)
    -- Near `y` we have `extend τ = inChart ∘ ψ ∘ shift`, because `v Z` has zero diagonal.
    have tri_diag (Z : Matrix n n ℂ) (i : n) : tri Z i i = (1 + Z) i i := by
      simp [tri, v, lowerLiePart, signMatrix]
    refine (comp_diff.comp y shift.differentiableAt).congr_of_eventuallyEq (factor.mono ?_)
    rintro y' ⟨tri_borel, h_factor⟩
    change extend τ y' = inChart (ψ (shift y'))
    simp only [← extend_eq τ y' _ h_factor, inChart, diagChar, tri_borel.mul_apply_diag ho hb,
      tri_diag, mul_zpow, prod_mul_distrib]
  refine ⟨fun z ↦ ℓ fun τ ↦ extend τ (z τ), fun h b hb h_block ↦ ?_⟩
  have mem (τ : Φ) : (h τ, b τ) ∈ factors (h τ * b τ) := ⟨hb τ, h_block τ, by simp [h_block]⟩
  refine ⟨analyticAt_of_eventually_differentiableAt ?_,
    by simp [← extend_eq _ _ (h _, b _) (mem _), ℓ.map_smul_univ]⟩
  have all_near : ∀ᶠ y in 𝓝 (fun τ ↦ h τ * b τ), ∀ τ, DifferentiableAt ℂ (extend τ) (y τ) :=
    nhds_pi.le (eventually_pi fun τ ↦
      (differentiable τ _ ⟨_, mem τ⟩).2.mono fun y hy ↦ (differentiable τ y hy).1)
  exact all_near.mono fun y hy ↦ ℓ.analyticAt.differentiableAt.comp y (by fun_prop)

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.formalDegree_pos _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# First properties of c_λ and its K-types

We study the function c_λ = `New.HCParam.dsCoeff` on U(diag ε). Here l = 2λ is a parameter, usually
assumed to satisfy `New.HCParam.HasGap`; K = `New.maxCompactU` has its Haar measure `New.haarK` of
mass one. We write m_w = `New.weightMinors` w for the product of principal minors that is the
coefficient of a highest vector for dominant w, and Λ = `New.HCParam.lowestKType` for the lowest
K-type; λ + ρ = `New.paramAddRho` l, with ρ half the sum of the roots positive for l. The first
properties of c_λ are read off from Flensted-Jensen's integral `New.HCParam.flenstedJensen` over K.
Then we compute ∫_K conj(m_ν(k)) c_λ(xkb) dk for a weight ν that is K-dominant for the order −l: it
is a constant times c_λ(x) c_λ(b) for ν = Λ, and 0 if ν − Λ is outside the cone
`New.HCParam.rootCone` of positive roots.

## Main definitions and results

* `New.dsCoeff_one`, `New.dsCoeff_of_mem_blockDiagAlg`, `New.dsCoeff_of_mem_maxCompactU`:
  c_λ(1) = 1, and c_λ = m_Λ on invertible block diagonal matrices, in particular on K.
* `New.dsCoeff_polar`: the formula for c_λ(p z q⁻¹) with p, q in K and z positive definite.
* `New.dsCoeff_inv`, `New.dsCoeff_neg`: inversion of g and λ ↦ −λ both conjugate c_λ(g).
* `New.integral_conj_weightMinors_lowestKType_mul_dsCoeff`,
  `New.integral_conj_weightMinors_mul_dsCoeff_eq_zero`: the projections of c_λ to its K-types.

Notions from other files:
* `New.USign`: for a vector of signs ε, the unitary group U(J) of the diagonal matrix J = diag(ε);
  `New.maxCompactU ε` is its compact subgroup K = U(diag ε) ∩ U(n).
* `New.HCParam.HasGap`: the entries of `l = 2λ` are distinct and congruent to #n − 1 mod 2, and
  `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.IsKDominant`: the weight w is K-dominant for the order o if w_j ≤ w_i whenever ε_i = ε_j and
  o_i < o_j.
* `New.HCParam.rootCone`: the integer vectors β with o · β ≤ 0 for every vector o that strictly
  reverses the order of l: the polar cone of these vectors o.

## Relation to the literature

Known result: Flensted-Jensen's function c_λ on U(p,q), classically the coefficient of the lowest
K-type of a discrete series, its first properties and its projections to K-types.

It is treated for U(p,q) and parameters with a gap, with the integrand written by principal minors;
existence of the discrete series is not assumed. Source: M. Flensted-Jensen, Discrete series for
semisimple symmetric spaces, Ann. of Math. 111 (1980) 253-311; B. Sun, Matrix coefficients of
cohomologically induced representations, Compositio Math. 143 (2007), Thm 1.1 (arXiv math/0403440);
A. Knapp, Representation Theory of Semisimple Groups (1986), ch. IX.
-/

/-! ## Value at one, polar formula and symmetries of c_λ -/

/-!
## The lowest K-type of c_λ and vanishing outside Λ + cone

The projection formula for c_λ(x k b) is proved for b near 1, by writing c_λ as Flensted-Jensen's
integral and averaging over a circle in K, and is continued analytically to every b in U(diag ε).
-/

section KTypeProjection

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.GRHReadable.New _root_.GRHReadable.New.DiscreteSeries

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {h : ℕ}

variable [DecidableEq n]

/-- c_λ has no `K`-type outside Λ + `l.rootCone`: for a parameter `l = 2λ` with a gap, `x`, `b` in
U(diag ε) and a weight ν that is `K`-dominant for the order `-l`, with ν − Λ outside the cone, ∫_K
conj(m_ν(k)) c_λ(x k b) dk = 0.

This is the form, for the one coefficient c_λ, of the fact that the `K`-types of the discrete series
lie in the cone above the lowest one (a consequence of Blattner's formula). -/
theorem New.integral_conj_weightMinors_mul_dsCoeff_eq_zero (hg : l.HasGap h) (x b : USign ε)
    {ν : n → ℤ} (hν : IsKDominant ε (-l) ν) (h_cone : ν - l.lowestKType ∉ l.rootCone) :
    ∫ k : maxCompactU ε, conj (weightMinors ν k) * l.dsCoeff ↑(x * k * b) ∂haarK ε = 0 := by
  -- `ν ≠ Λ`, since `0` lies in the cone.
  rw [integral_conj_weightMinors_mul_dsCoeff_eq_mul_ite hg x b hν fun _ ↦ h_cone,
    ite_eq_right fun h_eq ↦ h_cone (by simp [h_eq, HCParam.rootCone]), mul_zero]

end KTypeProjection
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.dsCoeff_one _root_.GRHReadable.New.formalDegree_pos _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# K-highest vectors, norm bounds, Casimir growth on the filtration, and analytic vectors

The setting is a `gl_n`-module with an invariant inner product and a lower bound, depending on `l`,
for the Casimir operator (`New.IsUnitaryCasimirGe l ρ`). It is studied through the increasing
filtration `M_s = New.GlModule.filtration ρ ε x` generated by a `K`-highest vector `x`. Signs
`ε_a = ±1` define `𝔨`, spanned by the `E_ab` with `ε_a = ε_b`. `Ω_K = ρ.casimirK ε` is the Casimir
operator of `K`, and `c_K = New.HCParam.casimirKValue l` is its value on a highest vector. Take a
parameter with a large gap (`New.HCParam.HasLargeGap`) and `x` of weight `Λ`
(`New.HCParam.lowestKType`). Then the file shows that `Ω_K` grows along the filtration. With norm
bounds on the `M_s` it also shows that a bounded coefficient map is determined on `x` by its values
at `1` on the `M_s`.

## Main definitions and results

* `New.HCParam.exists_highest_vector`: a nonzero finite-dimensional 𝔨-stable subspace contains a
  highest weight vector.
* `New.HCParam.IsKHighest.finite_filtration`: for an invariant inner product, M_s has finite
  dimension.
* `New.HCParam.IsKHighest.norm_apply_le_of_mem_filtration`: a matrix `X` maps `M_s` into `M_{s+1}`
  (`New.GlModule.apply_mem_filtration_succ`), with an explicit bound for the norm of this action
  (`New.HCParam.IsKHighest.norm_apply_le_mul_norm`).
* `New.mem_orthogonal_filtration_of_casimirK`: an eigenvector of `Ω_K` of eigenvalue at most
  `c_K(Λ) + s` that is orthogonal to `M_s` is orthogonal to every `M_t`.
* `New.HCParam.IsKHighest.coeffMap_eq_zero`: let `l` be a parameter with a gap, and let `ρ` satisfy
  `New.IsUnitaryCasimirGe l ρ`. Then a bounded coefficient map that vanishes at `1` on the module
  generated by a `K`-highest vector `x` vanishes on `x` at every `g`.

Notions from other files:
* `New.HCParam.IsKHighest`: x has weight ν and is killed by the compact raising operators.
* `New.GlModule.filtration`: M_0 = U(𝔨)x and M_{s+1} = M_s + Σ E_ab M_s.
* `New.HCParam.casimirKValue`: the integer |ν + ρ_c|² − |ρ_c|², the value of the Casimir operator of
  𝔨.
* `New.IsUnitaryCasimirGe`: the inner product of the gl_n-module H satisfies ⟨E_ab v, w⟩ = ε_aε_b⟨v,
  E_ba w⟩, and Re⟨y, Ωy⟩ ≥ κ_λ‖y‖² for the full Casimir operator Ω, with
  κ_λ = `New.HCParam.casimirValue l`.
* `New.HCParam.HasGap`: the entries of l = 2λ are distinct, have the parity of n - 1, and those with
  different signs ε are at least twice the gap apart; `New.HCParam.HasLargeGap A` asks for a gap of
  at least `gapThreshold n A`, which puts such entries at least `1000 (card n)³` apart.

## Relation to the literature

Known result: Lowest K-type and Casimir value determine a discrete series coefficient, via analytic
vectors. Here the setting is U(p,q), and no irreducibility is assumed. Proved here are two parts: a
growth estimate for the compact Casimir operator along the filtration, for parameters with large
gaps, and a vanishing criterion for coefficient maps on a highest vector by explicit norm bounds in
place of analyticity.

Source: R. Parthasarathy, Classification of discrete series by minimal K-type, Represent. Theory 19
(2015) 167-185, Thm 1.1; earlier Hotta-Parthasarathy, Invent. Math. 26 (1974) 133-178; Schmid, Ann.
of Math. 102 (1975) 535-564; Vogan-Zuckerman, Compositio 53 (1984) Prop 6.1; Nelson, Analytic
vectors, Ann. of Math. 70 (1959) 572-615.
-/

namespace New

/-!
## Highest vectors, weights of words and finiteness of M_s

An integer vector `l` orders the indices, so that `E_ab` is raising if `l_b < l_a` and lowering if
`l_a < l_b`.
-/

section HighestVectors

open _root_.GRHReadable.Finset _root_.Finset _root_.Pi _root_.Finset.Pi _root_.Submodule _root_.Module _root_.GRHReadable.New.GlModule _root_.LinearMap _root_.Module.End

variable {n : Type} [Fintype n] [DecidableEq n]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ε : n → ℤˣ} {l : HCParam ε} {ρ : GlModule n H} {ν : n → ℤ} {x : H} {s g : ℕ}

/-- Assume `New.IsUnitaryCasimirGe l ρ` (invariant inner product, Casimir lower bound). Let `l` be a
parameter of some gap `g` (`|λ i - λ j| ≥ g` when `ε i ≠ ε j`, `l = 2λ`) and `x` a `K`-highest
vector of any weight `ν`. Then each `M_s = ρ.filtration ε x s` is finite-dimensional. Here `M_0` is
the least subspace containing `x` stable under the `E a b` with `ε a = ε b`, and
`M_{s+1} = M_s + Σ E a b M_s`. -/
theorem HCParam.IsKHighest.finite_filtration (hx : l.IsKHighest ρ ν x) [hg : l.HasGap g]
    (hρ : IsUnitaryCasimirGe l ρ) (s : ℕ) : Module.Finite ℂ (ρ.filtration ε x s) := by
  induction s with
  -- step `s + 1` is a finite sum of images of the finite-dimensional step `s`
  | succ s ih => exact finite_sup ..
  | zero =>
    -- `ρ.filtration ε x 0` is spanned by its vectors `wx` with `w.length ≤ l ⬝ ν - l ⬝ μ`, `μ` the
    -- weight of `wx`: each compact lowering operator lowers the pairing with `l` by at least `1`.
    let G : Set H :=
      ↑(ρ.filtration ε x 0) ∩ (ρ.word · x) '' {w | l ⬝ᵥ wordWeight ν w + w.length ≤ l ⬝ᵥ ν}
    have h_span : ρ.filtration ε x 0 ≤ span ℂ G := by
      refine hx.filtration_le_of_word_mem _ (fun a b hε hab ↦ mapsTo_span ?_) fun w hw ↦ ?_
      · rintro _ ⟨y_mem, w, (hw : l ⬝ᵥ wordWeight ν w + w.length ≤ l ⬝ᵥ ν), rfl⟩
        refine ⟨E_mem_filtration y_mem hε, (a, b) :: w, ?_, by simp [word]⟩
        have h_wt : l ⬝ᵥ wordWeight ν ((a, b) :: w) = l ⬝ᵥ wordWeight ν w + (l a - l b) := by
          simp [wordWeight]
        grind
      · obtain rfl : w = [] := by simpa using hw
        exact subset_span ⟨self_mem_filtration, [], by simp [wordWeight]⟩
    -- The words with a nonzero value have bounded length, so `G` is finite.
    let N : ℕ := (l ⬝ᵥ (ν + ν + l) + l.casimirKValue ν).toNat
    have h_fin : G.Finite := by
      refine (((List.finite_length_le _ N).image (ρ.word · x)).insert 0).subset ?_
      rintro _ ⟨y_mem, w, (hw_pair : l ⬝ᵥ wordWeight ν w + w.length ≤ l ⬝ᵥ ν), rfl⟩
      refine or_iff_not_imp_left.2 fun (y_ne : ρ.word w x ≠ 0) ↦ ⟨w, ?_, rfl⟩
      -- `ρ.casimirK ε` is the scalar `l.casimirKValue ν` on `y = ρ.word w x`, and
      -- `⟪y, ρ.casimirK ε y⟫` is the sum of the `‖E b a y‖ ^ 2` over compact pairs, among them the
      -- `‖E a a y‖ ^ 2`. So the weight `μ` of `y` has `|μ|² ≤ l.casimirKValue ν`.
      have h_diag : ∑ a, (ε a * ε a).1 * ‖ρ.E a a (ρ.word w x)‖ ^ 2 ≤
          (inner ℂ (ρ.word w x) ((l.casimirKValue ν : ℂ) • ρ.word w x)).re := by
        rw [← casimirK_eq_smul_of_mem_filtration y_mem hx.casimirK_eq_smul, hρ.inner_casimir,
          Complex.ofReal_re]
        exact sum_le_sum fun a _ ↦ single_le_sum
          (f := fun b ↦ (ε a * ε b).1 * ‖ρ.E b a (ρ.word w x)‖ ^ 2) (by simp_all) (by simp)
      have h_wt : wordWeight ν w ⬝ᵥ wordWeight ν w ≤ l.casimirKValue ν := by
        rify [dotProduct, ← sq]
        simpa [hx.E_self_word_eq_smul, norm_smul, mul_pow, ← sum_mul, ← Complex.ofReal_pow,
          y_ne] using h_diag
      -- `0 ≤ |l + μ|² = |l|² + 2 l ⬝ μ + |μ|² ≤ |l|² + 2 (l ⬝ ν - w.length) + l.casimirKValue ν`,
      -- so `2 * w.length ≤ N`.
      have h_sq : 0 ≤ l ⬝ᵥ l + 2 * (l ⬝ᵥ wordWeight ν w) + wordWeight ν w ⬝ᵥ wordWeight ν w := by
        simpa [dotProduct_comm (wordWeight ν w) l, two_mul, add_assoc, star_trivial] using
          dotProduct_self_star_nonneg (l + wordWeight ν w)
      grind [dotProduct_add]
    exact .of_fg ((fg_span h_fin).of_le h_span)

end HighestVectors

/-!
## Norm bounds for the action of gl_n on M_s

* `New.IsKInvariantForm`: the form `∑ ⟪J_i u, J_i v⟫` is given by an operator that commutes with
  `𝔨`.
-/

section FiltrationNormBound

open _root_.GRHReadable.Finset _root_.Finset _root_.InnerProductSpace _root_.Complex _root_.Module _root_.ComplexOrder _root_.Fintype _root_.Submodule _root_.Int _root_.Finset.Int _root_.GRHReadable.New.GlModule _root_.Matrix.Norms.L2Operator _root_.Module.End

variable {n : Type} [Fintype n] [DecidableEq n]
  {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
  {ε : n → ℤˣ} {ν : n → ℤ} {l : HCParam ε} {ρ : GlModule n H} {x y : H} {s A L : ℕ}
  {J : I → End ℂ H}

/-- Let the inner product of `H` be invariant under 𝔲(diag ε) and satisfy Re⟨y, Ωy⟩ ≥ κ_λ‖y‖² for
all y, with Ω = `ρ.casimirK 1` and κ_λ = `l.casimirValue` (`New.IsUnitaryCasimirGe`). Let `l` be a
parameter of some gap `A`, and let `x` be a `K`-highest vector of weight `ν` with `|ν_a| ≤ L`. Let
`M_s` be the filtration generated by `x`, where `M_0` is the least subspace containing `x` stable
under the `E a b` with `ε a = ε b`, and `M_{s+1} = M_s + Σ_{a,b} E_ab M_s`; then for `y ∈ M_s` and
every matrix `X`, `‖ρ X y‖ ≤ (card n + 1)⁴ (L + 1 + s) ‖X‖ ‖y‖`, with `‖X‖` the `L²` operator
norm. -/
theorem HCParam.IsKHighest.norm_apply_le_mul_norm (hx : l.IsKHighest ρ ν x)
    (hρ : IsUnitaryCasimirGe l ρ) [hg : l.HasGap A] (hL : ∀ a : n, |ν a| ≤ L)
    (hy : y ∈ ρ.filtration ε x s) (X : Matrix n n ℂ) :
    ‖ρ X y‖ ≤ (Fintype.card n + 1) ^ 4 * (L + 1 + s) * ‖X‖ * ‖y‖ := by
  -- ∑ ‖E_ab y‖² = ⟨y, (2Ω_K − Ω) y⟩, where Ω_K ≤ n N (N + n) on M_s, N = L + s, and
  -- −Ω ≤ −κ_λ ≤ n³/4. Cauchy–Schwarz in X = ∑ X_ab E_ab then gives the bound.
  let N : ℝ := L + s
  have : Module.Finite ℂ (ρ.filtration ε x s) := hx.finite_filtration hρ s
  -- The weights of words of length ≤ s have entries of size ≤ L + s, which bounds their `c_K`.
  have cK_le (w : List (n × n)) (hw : w.length ≤ s) :
      l.casimirKValue (wordWeight ν w) ≤ ∑ _a : n, ((L + s) * (L + s + card n) : ℤ) := by
    refine sum_le_sum fun a _ ↦ ?_
    have h_wt : |wordWeight ν w a| ≤ L + s := by grind [abs_wordWeight_sub_le ν w a, hL a]
    grw [le_abs_self (wordWeight ν w a * _), abs_mul, abs_add_le, abs_twoRho_le]
    gcongr
  -- An upper bound from `casimirK_bound_of_highest`: take `α = -1` and the inner product itself
  -- (`J = ![1]`, `D = 1`).
  have ΩK_le : re ⟪y, ρ.casimirK ε y⟫_ℂ ≤ card n * (N * (N + card n)) * ‖y‖ ^ 2 := by
    have h_form : IsKInvariantForm ε ρ ![1] := ⟨1, by simp⟩
    have h_neg (w : List (n × n)) (hw : w.length ≤ s) :
        -(card n * (N * (N + card n))) ≤ (-1 : ℝ) * l.casimirKValue (wordWeight ν w) := by
      simpa [N] using (cast_le (R := ℝ)).2 (cK_le w hw)
    simpa using hx.casimirK_bound_of_highest hρ (-1) _ le_rfl
      (fun a b hab v hv ↦ E_mem_filtration hv hab) h_form hy fun w _ hw ↦ h_neg w hw
  -- ⟨y, Ω y⟩ = ∑ ε_a ε_b ‖E_ba y‖² (`inner_casimir`), and a noncompact pair has ε_a ε_b = −1.
  have sum_eq : ∑ p : n × n, ‖ρ.E p.1 p.2 y‖ ^ 2 =
      2 * re ⟪y, ρ.casimirK ε y⟫_ℂ - re ⟪y, ρ.casimirK 1 y⟫_ℂ := by
    simp only [hρ.inner_casimir, sum_prod_type_right, sum_filter, Complex.ofReal_re, mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    by_cases hab : ε a = ε b
    · simp [hab, two_mul]
    · simp [units_ne_iff_eq_neg.1 hab]
  -- κ_λ = ∑ (l_a² − (2ρ)_a²) / 4, and |(2ρ)_a| ≤ n.
  have cas_ge : -l.casimirValue ≤ card n ^ 3 / 4 := by
    have term (a : n) : -(card n ^ 2 / 4 : ℝ) ≤ (l a ^ 2 - twoRho l ⊤ a ^ 2) / 4 := by
      have h_abs : |(twoRho l ⊤ a : ℝ)| ≤ card n := mod_cast abs_twoRho_le _ a l
      nlinarith [abs_le.1 h_abs, sq_nonneg (l a : ℝ)]
    grw [HCParam.casimirValue, ← term]
    simp [pow_succ', mul_div_assoc]
  let C : ℝ := 2 * (card n * (N * (N + card n))) + card n ^ 3 / 4
  have sum_le : ∑ p : n × n, ‖ρ.E p.1 p.2 y‖ ^ 2 ≤ C * ‖y‖ ^ 2 := by
    unfold C
    nlinarith [sq_nonneg ‖y‖, hρ.casimirValue_mul_le y]
  -- Bound each `‖X a b‖` by `‖X‖`, square, and apply Cauchy–Schwarz over the pairs `(a, b)`.
  have h_norm : ‖ρ X y‖ ≤ ‖X‖ * ∑ p : n × n, ‖ρ.E p.1 p.2 y‖ := by
    simp only [ρ.apply_eq_sum X, LinearMap.sum_apply, LinearMap.smul_apply]
    grw [← sum_prod_type', norm_sum_le, norm_smul_le, norm_apply_le_l2_opNorm, ← mul_sum]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  calc ‖ρ X y‖ ^ 2 ≤ ‖X‖ ^ 2 * (∑ p : n × n, ‖ρ.E p.1 p.2 y‖) ^ 2 := by grw [h_norm, mul_pow]
    _ ≤ ‖X‖ ^ 2 * (#(univ : Finset (n × n)) * (C * ‖y‖ ^ 2)) := by
        grw [sq_sum_le_card_mul_sum_sq, sum_le]
    _ ≤ ((card n + 1) ^ 4 * (L + 1 + s) * ‖X‖ * ‖y‖) ^ 2 := by
        -- The difference of the two sides is a polynomial with nonnegative coefficients.
        rw [← sub_nonneg, card_univ, card_prod, Nat.cast_mul]
        unfold C N
        ring_nf
        positivity

end FiltrationNormBound

end New

/-!
## Growth of Ω_K along the filtration

A large gap of the parameter (`New.HCParam.HasLargeGap`: the gap is at least `gapThreshold n A`) is
assumed where the growth is proved.

* `New.IsDetectingFamily`: a finite family of operators that kills `M_kᗮ`, detects step `k` of the
  filtration, and bounds `Ω_K` from below by `c_K(Λ) + 2 k`.
-/

section CasimirGrowth

open _root_.GRHReadable.Finset _root_.Finset _root_.InnerProductSpace _root_.Submodule _root_.Fintype _root_.Complex _root_.GRHReadable.New.GlModule _root_.Ring

/-- Let `ρ` be a gl_n-module structure on the inner product space `H`, let `l` have gap
`500 n³ + A`, and let `Λ = l.lowestKType`. Let the inner product be `𝔲(diag ε)`-invariant with
Casimir operator `ρ.casimirK 1 ≥ l.casimirValue`, and let `w` be a word of length at most one.
Suppose a `K`-highest vector `z` of weight `wordWeight Λ w` (`Λ` plus `Σ (e_a − e_b)` over `w`) is
orthogonal to step 0, `U(𝔨) x`, of the filtration generated by `x ∈ H`, but not to `ρ.word w x`.
Then the value `casimirKValue` of the compact Casimir operator at the weight of `z` exceeds its
value at `Λ` by at least `4 card n + 2`. -/
theorem New.casimirKValue_lowestKType_add_le {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} {A : ℕ} {l : HCParam ε}
    {ρ : GlModule n H} {x z : H} [hl : l.HasLargeGap A] (hρ : IsUnitaryCasimirGe l ρ)
    (hz_perp : z ∈ (ρ.filtration ε x 0)ᗮ) {w : List (n × n)} (hw : w.length ≤ 1)
    (hz_high : l.IsKHighest ρ (wordWeight l.lowestKType w) z) (h_inner : ⟪ρ.word w x, z⟫_ℂ ≠ 0) :
    l.casimirKValue l.lowestKType + 4 * Fintype.card n + 2 ≤
      l.casimirKValue (wordWeight l.lowestKType w) := by
  match w, hw with
  | [], _ => cases h_inner (hz_perp _ self_mem_filtration)
  | [(a, b)], _ =>
    -- The root `(a, b)` is noncompact, since `ρ.E a b x` is not in `ρ.filtration ε x 0`.
    have hab : ε a ≠ ε b := fun e ↦ h_inner (hz_perp _ (E_mem_filtration self_mem_filtration e))
    have hab_ne : a ≠ b := ne_of_apply_ne ε hab
    have h_separated : 1000 * (Fintype.card n : ℤ) ^ 3 ≤ |l a - l b| := by
      have h_threshold := hl.gap a b hab
      rify [gapThreshold] at h_threshold ⊢
      linarith [A.cast_nonneg (α := ℝ)]
    -- The weight of `z` is `Λ + μ` with `μ = e_a - e_b`, and the Casimir bound applies to it.
    let μ : n → ℤ := Pi.single a 1 - Pi.single b 1
    have h_lower : -(Fintype.card n : ℤ) ^ 3 - 2 ≤ l a - l b := by
      have h_bound : 0 ≤ ∑ i : n, ((Fintype.card n : ℤ) ^ 2 + μ i * (μ i + l i)) :=
        hz_high.sum_card_sq_add_mul_nonneg hρ fun hz_zero ↦ h_inner (by simp [hz_zero])
      simp [μ, sum_add_distrib, mul_add, sub_mul, mul_sub, Pi.single_apply, hab_ne,
        hab_ne.symm] at h_bound
      linarith
    have h_casimir_diff : l.casimirKValue (wordWeight l.lowestKType [(a, b)]) =
        l.casimirKValue l.lowestKType + 2 * (l.lowestKType a - l.lowestKType b) + 2 +
          (twoRho l (fun i j ↦ ε i = ε j) a - twoRho l (fun i j ↦ ε i = ε j) b) := by
      simp [HCParam.casimirKValue, sub_mul, wordWeight, mul_add, Pi.single_apply, mul_sub,
        sum_add_distrib, add_mul, hab_ne, hab_ne.symm]
      ring
    -- By `h_separated` and `h_lower`, `l a - l b ≥ 1000 n³`. By `two_mul_lowestKType` the
    -- difference of the values differs from `l a - l b + 2` by counts `twoRho` of size at most `n`.
    grind [two_mul_lowestKType, twoRho, card_pos_iff.mpr ⟨a⟩, le_self_pow₀]

/-- Let `l` have a large gap, the inner product be invariant with the lower bound for the Casimir
operator (`New.IsUnitaryCasimirGe l ρ`), and `x` be `K`-highest of weight
`Λ = l.lowestKType`. Let `P` commute with the compact `ρ.E c d`, have kernel `M_0ᗮ`, where
`M_0 = ρ.filtration ε x 0`, and satisfy `IsKInvariantForm` (that is, `⟪P u, P v⟫ = ⟪u, D v⟫` for an
operator `D` that commutes with the compact `ρ.E c d`). Suppose that the form of `Ω_K` at every
`P a` is `casimirKValue Λ * ‖P a‖²`. Then for `a ∈ M_0ᗮ` the sum of the `‖P (ρ.E q p a)‖²` over all
`(p, q)` is at most the sum of the real parts of the cross terms of `ρ.E d c (P (ρ.E q p a))` with
`P (⁅ρ.E q p, ρ.E d c⁆ a)`, over the compact pairs `(c, d)` and all `(p, q)`; both have a factor
2 in the statement. -/
theorem New.sum_norm_sq_le_sum_re_inner_lie {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} {A : ℕ} {l : HCParam ε}
    {ρ : GlModule n H} {x : H} [hl : l.HasLargeGap A] (h : IsUnitaryCasimirGe l ρ)
    (hx : l.IsKHighest ρ l.lowestKType x) {P : Module.End ℂ H}
    (P_comm : ∀ c d : n, ε c = ε d → ∀ v : H, P (ρ.E c d v) = ρ.E c d (P v))
    (P_eq_zero : ∀ {a : H}, P a = 0 ↔ a ∈ (ρ.filtration ε x 0)ᗮ) (P_adj : IsKInvariantForm ε ρ ![P])
    (casimir_zero : ∀ a : H,
      (∑ c : n, ∑ d : n, if ε c = ε d then ‖ρ.E d c (P a)‖ ^ 2 else 0) =
        l.casimirKValue l.lowestKType * ‖P a‖ ^ 2)
    (a : H) (ha : a ∈ (ρ.filtration ε x 0)ᗮ) :
    ∑ p : n, ∑ q : n, 2 * ‖P (ρ.E q p a)‖ ^ 2 ≤
      ∑ p : n, ∑ q : n, ∑ c : n, ∑ d : n with ε c = ε d,
        2 * re ⟪ρ.E d c (P (ρ.E q p a)), P (⁅ρ.E q p, ρ.E d c⁆ a)⟫_ℂ := by
  have : ∀ s : ℕ, Module.Finite ℂ ↥(ρ.filtration ε x s) := hx.finite_filtration h
  let M : ℕ → Submodule ℂ H := ρ.filtration ε x
  -- Only the component `y` of `a` in `M 1` contributes.
  obtain ⟨y, hy, z, hz, rfl⟩ := (M 1).exists_add_mem_mem_orthogonal a
  rw [add_mem_cancel_right (orthogonal_le le_sup_left hz)] at ha
  have h_component (X : Matrix n n ℂ) : P (ρ X (y + z)) = P (ρ X y) := by
    rw [map_add, map_add, P_eq_zero.mpr (map_mem_orthogonal_filtration h hz), add_zero]
  -- `N` is the left side at `y` up to the factor 2, `C` the cross term and `R` the square of the
  -- commutator term.
  let N : ℝ := ∑ p : n, ∑ q : n, ‖P (ρ.E q p y)‖ ^ 2
  let C : ℝ := ∑ p : n, ∑ q : n, ∑ c : n, ∑ d : n with ε c = ε d,
    re ⟪ρ.E d c (P (ρ.E q p y)), P (⁅ρ.E q p, ρ.E d c⁆ y)⟫_ℂ
  let R : ℝ := ∑ p : n, ∑ q : n, ∑ c : n, ∑ d : n with ε c = ε d,
    ‖P (⁅ρ.E d c, ρ.E q p⁆ y)‖ ^ 2
  suffices h_NC : N ≤ C by
    simpa [N, C, -map_sub, -map_add, ← map_bracket, h_component, ← mul_sum, lie_def] using h_NC
  -- On `M 1 ⊖ M 0`, `Ω_K` gains at least `4 n + 2`: `casimirKValue_lowestKType_add_le` gives this
  -- on highest vectors, and `casimirK_bound_of_highest` extends it to all vectors.
  have hU_stable : ∀ c d : n, ε c = ε d → M 1 ⊓ (M 0)ᗮ ∈ (ρ.E c d).invtSubmodule := by
    simp_all [← P_eq_zero, M, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem, E_mem_filtration]
  have lower : (l.casimirKValue l.lowestKType + 4 * Fintype.card n + 2) * N ≤
      ∑ p : n, ∑ q : n, ∑ c : n, ∑ d : n with ε c = ε d, ‖P (ρ.E q p (ρ.E d c y))‖ ^ 2 := by
    have h_form : ∑ p : n, ∑ q : n, re ⟪P (ρ.E q p y), P (ρ.E q p (ρ.casimirK ε y))⟫_ℂ =
        ∑ p : n, ∑ q : n, ∑ c : n, ∑ d : n with ε c = ε d, ‖P (ρ.E q p (ρ.E d c y))‖ ^ 2 := by
      simpa [sum_prod_type, ← ofReal_pow] using
        congrArg re ((P_adj.mul_E h).sum_inner_casimirK h y y)
    simpa [N, sum_prod_type, h_form] using hx.casimirK_bound_of_highest h 1
      (l.casimirKValue l.lowestKType + 4 * card n + 2) inf_le_left hU_stable (P_adj.mul_E h)
      ⟨hy, ha⟩ fun w ⟨u, hu, hu_high, h_inner⟩ hw ↦ by
        simpa using Int.cast_mono (R := ℝ)
          (casimirKValue_lowestKType_add_le h hu.2 hw hu_high h_inner)
  -- By `map_single_mul_single` a commutator is a difference of two terms, each zero for all but
  -- `n` pairs `(c, d)`.
  have upper : R ≤ 4 * Fintype.card n * N := by
    calc R ≤ ∑ p : n, ∑ q : n, ∑ c : n, ∑ d : n,
          2 * (‖P ((if c = q then ρ.E d p else 0) y)‖ ^ 2 +
            ‖P ((if p = d then ρ.E q c else 0) y)‖ ^ 2) := by
          simp only [R, lie_def, ← map_bracket, map_sub, map_single_mul_single,
            LinearMap.sub_apply]
          grw [filter_subset, norm_sub_le, add_sq_le]
      _ = 4 * Fintype.card n * N := by
          simp [N, DFunLike.ite_apply, apply_ite (‖P ·‖), sum_add_distrib, ← mul_sum, mul_add]
          rw [sum_comm]
          ring
  -- Expand the square of `P (E_qp E_dc y) = E_dc (P (E_qp y)) + P (⁅E_qp, E_dc⁆ y)`.
  have h_square (p q c d : n) (hcd : ε d = ε c) : ‖P (ρ.E q p (ρ.E d c y))‖ ^ 2 =
      ‖ρ.E d c (P (ρ.E q p y))‖ ^ 2 +
        2 * re ⟪ρ.E d c (P (ρ.E q p y)), P (⁅ρ.E q p, ρ.E d c⁆ y)⟫_ℂ +
        ‖P (⁅ρ.E d c, ρ.E q p⁆ y)‖ ^ 2 := by
    simp [lie_def, P_comm d c hcd, norm_sub_sq (𝕜 := ℂ), ← ofReal_pow]
    ring
  have expand : (∑ p : n, ∑ q : n, ∑ c : n, ∑ d : n with ε c = ε d,
      ‖P (ρ.E q p (ρ.E d c y))‖ ^ 2) = l.casimirKValue l.lowestKType * N + 2 * C + R := by
    simp +contextual [N, C, R, h_square, casimir_zero, sum_filter, ite_add_zero, sum_add_distrib,
      mul_sum]
  linarith

/-- Let `l` be a parameter for the signs `ε` with gap `500 n³ + A` (`l.HasLargeGap A`). Assume the
inner product is invariant under 𝔲(diag ε) and the Casimir operator is bounded below by
`l.casimirValue` (`New.IsUnitaryCasimirGe l ρ`), and let `x` be `K`-highest of weight
`Λ = l.lowestKType`. Then for each `k` some finite family of operators on `H` detects step `k` of
the filtration `ρ.filtration ε x` generated by `x`, in the sense of `New.IsDetectingFamily`. -/
theorem New.exists_detecting_family {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} {A : ℕ} {l : HCParam ε}
    {ρ : GlModule n H} {x : H} [hl : l.HasLargeGap A] (h : IsUnitaryCasimirGe l ρ)
    (hx : l.IsKHighest ρ l.lowestKType x) (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (J : I → Module.End ℂ H), IsDetectingFamily l ρ x k J := by
  -- Take the operators `P * E₁ * ⋯ * E_k`, with `P` the projection onto `ρ.filtration ε x 0`.
  induction k with
  | succ k ih =>
    obtain ⟨I, _, J, hJ⟩ := ih
    exact ⟨n × n × I, inferInstance, _, hJ.mul_E h⟩
  | zero =>
    have : Module.Finite ℂ (ρ.filtration ε x 0) := hx.finite_filtration h 0
    let P : H →ₗ[ℂ] H := (ρ.filtration ε x 0).starProjection.toLinearMap
    have P_comm (c d : n) (e : ε c = ε d) (v : H) : P (ρ.E c d v) = ρ.E c d (P v) :=
      eq_starProjection_of_mem_of_inner_eq_zero (E_mem_filtration (coe_mem _) e) fun w hw ↦ by
        simp [P, ← map_sub, h.inner_E_left,
          starProjection_inner_eq_zero v _ (E_mem_filtration hw e.symm)]
    have P_eq_zero {a : H} : P a = 0 ↔ a ∈ (ρ.filtration ε x 0)ᗮ :=
      starProjection_apply_eq_zero_iff _
    have P_adj : IsKInvariantForm ε ρ ![P] :=
      ⟨P * P, fun c d e ↦ LinearMap.ext fun v ↦ by simp [P_comm c d e],
        fun u v ↦ by simp [P, inner_starProjection_left_eq_right]⟩
    -- `Ω_K` is the scalar `l.casimirKValue l.lowestKType` on `ρ.filtration ε x 0`.
    have casimir_zero (a : H) : (∑ c : n, ∑ d : n, if ε c = ε d then ‖ρ.E d c (P a)‖ ^ 2 else 0) =
        l.casimirKValue l.lowestKType * ‖P a‖ ^ 2 := by
      have eigen : ρ.casimirK ε (P a) = (l.casimirKValue l.lowestKType : ℂ) • P a :=
        casimirK_eq_smul_of_mem_filtration (coe_mem _) hx.casimirK_eq_smul
      simpa +contextual [h.inner_casimir, sum_filter, -Units.val_mul, ← ofReal_pow]
        using congrArg (fun v ↦ re ⟪P a, v⟫_ℂ) eigen
    refine ⟨Fin 1, inferInstance, ![P], P_adj, fun a ha 0 ↦ P_eq_zero.mpr ha,
      fun a ha 0 ↦ sum_norm_sq_le_sum_re_inner_lie h hx P_comm P_eq_zero P_adj casimir_zero a ha,
      fun a _ h_zero ↦ P_eq_zero.mp (h_zero 0), fun a _ ↦ ?_⟩
    -- `P` commutes with the compact `ρ.E d c`, so the bound is the equality `casimir_zero`.
    simp +contextual [sum_filter, P_comm, casimir_zero, lie_def]

/-- `Ω_K` grows along the filtration `M_s = New.GlModule.filtration`. Let `l` have a large gap
(`New.HCParam.HasLargeGap`), the inner product be invariant with the lower bound for the Casimir
operator, and `x` be `K`-highest of weight `Λ`. An eigenvector `a` of `Ω_K` with real eigenvalue
`θ ≤ c_K(Λ) + s` that is orthogonal to `M_s` is orthogonal to every `M_t`. -/
theorem New.mem_orthogonal_filtration_of_casimirK {n : Type} [Fintype n] [DecidableEq n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : n → ℤˣ} {A : ℕ} {l : HCParam ε}
    {ρ : GlModule n H} {x : H} {θ : ℝ} (s : ℕ) [hl : l.HasLargeGap A] (h : IsUnitaryCasimirGe l ρ)
    (hx : l.IsKHighest ρ l.lowestKType x) (a : H) (ha : ρ.casimirK ε a = (θ : ℂ) • a)
    (hθ : θ ≤ l.casimirKValue l.lowestKType + s) (ha_perp : a ∈ (ρ.filtration ε x s)ᗮ) (t : ℕ) :
    a ∈ (ρ.filtration ε x t)ᗮ := by
  -- By induction `a` is orthogonal to the steps before `t`; test it with the family of level `t`.
  induction t using Nat.strong_induction_on with
  | _ t ih
  obtain ⟨I, _, J, hJ⟩ := exists_detecting_family h hx t
  by_cases h_zero : ∀ i : I, J i a = 0
  · exact hJ.mem_orthogonal a ih h_zero
  -- If `J` does not kill `a`, then `c_K(Λ) + 2 t ≤ θ ≤ c_K(Λ) + s`, so `t ≤ s`.
  obtain ⟨i, hi⟩ := not_forall.1 h_zero
  have h_pos : 0 < ∑ i : I, ‖J i a‖ ^ 2 :=
    sum_pos' (fun j _ ↦ sq_nonneg ‖J j a‖) ⟨i, mem_univ i, by positivity⟩
  have h_eigen : θ * ∑ i : I, ‖J i a‖ ^ 2 =
      ∑ i : I, ∑ c : n, ∑ d : n with ε c = ε d, ‖J i (ρ.E d c a)‖ ^ 2 := by
    simpa [ha, ← ofReal_pow, ← mul_sum] using
      congrArg re (hJ.isKInvariantForm.sum_inner_casimirK h a a)
  have h_le : (l.casimirKValue l.lowestKType + 2 * t) * ∑ i : I, ‖J i a‖ ^ 2 ≤
      θ * ∑ i : I, ‖J i a‖ ^ 2 :=
    ((hJ.casimirK_bound a ih).trans (by gcongr; exact sub_le_self _ (sq_nonneg _))).trans_eq
      h_eigen.symm
  refine orthogonal_le (filtration_mono ((Nat.cast_le (α := ℝ)).1 ?_)) ha_perp
  linarith [le_of_mul_le_mul_right h_le h_pos, t.cast_nonneg (α := ℝ)]

end CasimirGrowth

/-!
## Analytic vectors and adjoints for invariant forms

The vanishing of coefficient maps on highest vectors, and links between a representation `ϖ` of
`New.USign ε`, the unitary group of `diag ε`, and the `gl n`-module `ρ` that is its derivative
along `ι` (`New.IsDerivedAction`).

* `New.IsDerivedAction.isCoeffMap`: `g ↦ φ ∘ ϖ g ∘ ι` is a coefficient map for each continuous
  linear `φ`.
-/

section AnalyticVectors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.InnerProductSpace _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.Real _root_.Int

namespace New

variable {n : Type} [Fintype n] [DecidableEq n]
  {M X H : Type*} [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ} {l : HCParam (n := n) ε}
  {ρ : GlModule n M} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup H]
  {ϖ : USign ε →* X →L[ℂ] X} {ι : M →ₗ[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ} {A : ℕ}

/-- A coefficient map that vanishes at `1` on the filtration of a `K`-highest vector vanishes on
that vector everywhere. Let `x` be `K`-highest of weight `ν` in a `gl n`-module whose inner product
is invariant under `𝔲(ε)` and satisfies the Casimir lower bound for the parameter `l` of gap `gap`
(`New.IsUnitaryCasimirGe l ρ`). Let `c` be a scalar coefficient map (the derivative of
`t ↦ c (g exp tY) v` is `c (g exp tY) (ρ Y v)`) with `‖c g v‖ ≤ D ‖v‖`. If `c 1` vanishes on every
step of the filtration generated by `x`, then `c g x = 0` for all `g`. -/
theorem HCParam.IsKHighest.coeffMap_eq_zero [InnerProductSpace ℂ H] {ρ : GlModule n H} {ν : n → ℤ}
    {x : H} {D : ℝ} {gap : ℕ} [l.HasGap gap] (hx : l.IsKHighest ρ ν x)
    (h_inv : IsUnitaryCasimirGe l ρ)
    {c : USign ε → H →ₗ[ℂ] ℂ} (h_coef : ρ.IsCoeffMap c)
    (h_bdd : ∀ (g : USign ε) (v : H), ‖c g v‖ ≤ D * ‖v‖)
    (h_one : ∀ s : ℕ, ∀ v ∈ ρ.filtration ε x s, c 1 v = 0) (g : USign ε) :
    c g x = 0 := by
  -- Every `g` is a product of two exponentials, so it suffices to show: if `c g` kills all steps
  -- of the filtration, then so does `c (g * expU Y)`.
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ i, |ν i|.toNat ≤ R := Finite.exists_le _
  obtain ⟨Y₁, Y₂, rfl⟩ := exists_eq_expU_mul_expU g
  suffices h_step : ∀ Y g, (∀ s, ∀ v ∈ ρ.filtration ε x s, c g v = 0) →
      ∀ s, ∀ v ∈ ρ.filtration ε x s, c (g * expU Y) v = 0 by
    simpa using h_step Y₂ _ (h_step Y₁ 1 h_one) 0 x ρ.self_mem_filtration
  intro Y g hg
  let growth : ℝ := (card n + 1) ^ 4 * ‖Y.1‖
  let decay (t : ℝ) : ℝ := exp (-exp 1 * (growth + 1) * t)
  -- `f_v t = c (g * expU (t • Y)) v` has `f_v 0 = 0` and `f_v' = f_{Y v}`. For every `m` it stays
  -- below this barrier, by downward induction on `s`.
  have h_bound (m s : ℕ) : ∀ v ∈ ρ.filtration ε x s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖c (g * expU (t • Y)) v‖ ≤ exp (m * -decay t) * (exp (R + 1 + s) * (|D| * ‖v‖ + 1)) := by
    induction hk : m - s using Nat.strong_induction_on generalizing s with | _ k ih => ?_
    intro v hv
    have hYv_le : ‖ρ Y v‖ ≤ (card n + 1) ^ 4 * (R + 1 + s) * ‖Y.1‖ * ‖v‖ :=
      hx.norm_apply_le_mul_norm h_inv (fun i ↦ toNat_le.1 (hR i)) hv Y
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (HasDerivAt.continuousOn fun t _ ↦ h_coef g Y v t)
      (fun t _ ↦ (h_coef g Y v t).hasDerivWithinAt)
      (by simp [hg s v hv]; positivity) (fun _ ↦ hasDerivAt_deriv_iff.2 (by fun_prop))
      fun t ⟨ht_nonneg, ht_lt⟩ h_touch ↦ ?_
    -- where `f_v` touches the barrier, `‖f_v t‖ ≤ D * ‖v‖` forces `R + 1 + s < m * decay t ≤ m`
    have h_lt : R + 1 + s < m * decay t := by
      have h_le := h_touch.ge
      grw [h_bdd, le_abs_self D, lt_add_one (_ * _)] at h_le
      simpa [← exp_add, field] using h_le
    have hs : s < m := by
      rify
      nlinarith [show decay t ≤ 1 by simp [decay]; positivity]
    -- `‖Y v‖ ≤ growth * (R + 1 + s) * ‖v‖`, and `R + 1 + s` is below `m * decay t`
    have h_deriv_lt : |D| * ‖ρ Y v‖ + 1 < (growth + 1) * (m * decay t) * (|D| * ‖v‖ + 1) := by
      grw [hYv_le, ← h_lt, ← sub_nonneg]
      simp only [growth]
      ring_nf
      positivity
    -- as `s < m` the induction hypothesis bounds `f_v' = f_{Y v}` below the barrier's derivative
    calc _ ≤ exp (m * -decay t) * (exp (R + 1 + (s + 1 : ℕ)) * (|D| * ‖ρ Y v‖ + 1)) :=
          ih _ (by omega) (s + 1) rfl _ (GlModule.apply_mem_filtration_succ hv Y) t
            ⟨ht_nonneg, ht_lt.le⟩
      _ < exp (m * -decay t) * (exp (R + 1 + (s + 1 : ℕ)) *
          ((growth + 1) * (m * decay t) * (|D| * ‖v‖ + 1))) := by gcongr
      _ = deriv (fun t ↦ exp (m * -decay t) * (exp (R + 1 + s) * (|D| * ‖v‖ + 1))) t := by
          simp (disch := fun_prop) [decay, exp_add]
          ring
  -- at `t = 1` the barriers are summable in `m`, so the constant that they bound is `0`
  intro s v hv
  simpa using (summable_const_iff _).1 <|
    (Summable.mul_right _ (summable_exp_nat_mul_iff.2 (neg_lt_zero.2 (exp_pos _)))).of_norm_bounded
      fun m ↦ h_bound m s v hv 1 (by simp)

end New

end AnalyticVectors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decay, tail bounds and the L² model of the discrete series coefficient c_λ

Let `G = New.USign ε` be the unitary group of `diag ε`, let `l = 2λ` be a parameter, and let
`c_λ = New.HCParam.dsCoeff l` be its discrete series matrix coefficient. Norms of matrices are
operator norms on Euclidean space, and `a_g = New.blockDiagPart ε g` is the block diagonal part of
`g`. When `l` has gap `h`, Fischer's inequality gives `|c_λ(g)|² |det a_g|^h ≤ 1`, and the lower
bound `(‖g‖/2)² ≤ |det a_g|` turns this into polynomial decay of `c_λ`. The decay yields the
realisation of the module `U(𝔤)c_λ` in `L²(G)`. The file also gives explicit Lipschitz and tail
estimates for `l` with a big gap (`New.HCParam.HasLargeGap`) and entries bounded by `L`. Their
constants are polynomial in `L`.

## Main definitions and results

* `New.DiscreteSeries.norm_dsCoeff_le_pow`: if `l` has gap `h` (`New.HCParam.HasGap`) and `n` is
  nonempty, then |c_λ(g)| ≤ (2/‖g‖)^c for natural numbers c ≤ h.
* `New.HCParam.DsModule`, `New.HCParam.dsAction`, `New.HCParam.dsGenerator`: the module, its
  `gl n`-action by right derivatives, and its generator, which is `K`-highest by
  `New.isKHighest_dsGenerator`.
* `New.exists_smear_dsCoeffSmooth_eq`: every element of the module is an average
  ∫ α(y⁻¹) c_λ(g y) dy against a bump function α (a smearing of c_λ). This gives the decay bound
  `New.HCParam.HasLargeGap.exists_decay_bound`.
* `New.dsCoeff_schur_orthogonality`: Schur's product formula with the formal degree
  `New.HCParam.formalDegree`.
* `New.HCParam.HasLargeGap.toL2`: the embedding in `L²(G)`. The action is the derivative of right
  translation (`New.HCParam.HasLargeGap.isDerivedAction_toL2`), and each function is its own matrix
  coefficient against the generator
  (`New.HCParam.HasLargeGap.inner_toL2_dsGenerator_rightRegularL2`).
* `New.HCParam.HasLargeGap.isUnitaryCasimirGe`: the induced inner product is invariant, and the
  Casimir operator is at least `New.HCParam.casimirValue l`.

Notions from other files:
* `New.HCParam.IsKHighest`: a vector x of a gl_n-module is K-highest of weight ν if each E_aa acts
  on it by ν_a and the compact raising operators kill it.
* `New.HCParam.dsCoeff`: the function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block
  diagonal part of g and Ξ the normalised integral `New.HCParam.flenstedJensen`.
* `New.HCParam.HasGap`: the entries of `l = 2λ` are distinct and congruent to `n − 1` mod 2, and
  `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.formalDegree`: for signs ε and l = 2λ, the reciprocal of the integral of |c_λ|² over
  U(diag ε) for the Haar measure normalised by the compact dual.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`,
`Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` and `Lib.DiscreteSeries.CuspKernel` for sources.
-/

noncomputable section

/-! ## Right translation on L²(U(diag ε)) as a unitary representation -/

/-!
## The module U(𝔤)c_λ and its L² model

Conventions: `New.HCParam.HasLargeGap l A` is gap `500 n³ + A`; `K = U(diag ε) ∩ U(n)`; `casimirK 1`
(all signs equal) is the Casimir operator `Ω = ∑ E_ab E_ba` of `gl n`.
-/

section SchurOrthogonality

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Complex _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.GlModule _root_.InnerProductSpace _root_.Real _root_.Matrix.Norms.L2Operator _root_.Submodule _root_.MeasureTheory.Lp _root_.Real.Lp _root_.MeasureTheory.Lp.simpleFunc _root_.MeasureTheory.MemLp

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {h A : ℕ} {l : HCParam ε}

/-! ### The module generated by `c_λ` -/

/-- Let `l = 2λ` have gap h (entries distinct and congruent to `card n - 1` mod 2, with |λ i - λ
j| ≥ h whenever ε i ≠ ε j). Then the generator c_λ = `l.dsCoeff` of the module U(𝔤)c_λ, with gl_n
acting by right derivatives (`dsAction`), is a highest vector of weight `l.lowestKType` for
K = U(diag ε) ∩ U(n). That is, each `E a a` acts on it by `lowestKType a`, and it is killed by every
`E a b` with ε a = ε b and l b < l a. Here `lowestKType` is Λ = λ + ρ - 2ρ_c, with ρ the half sum of
the roots positive for l and 2ρ_c the sum of the compact ones (ε i = ε j), i.e. the highest weight
of the lowest K-type. -/
theorem isKHighest_dsGenerator (hg : l.HasGap h) :
    l.IsKHighest l.dsAction l.lowestKType l.dsGenerator := by
  -- On the group `dsCoeff` agrees with `F y = (-l).dsCoeff y⁻¹`, which is holomorphic at `g` and
  -- is scaled by `diagChar l.lowestKType x` from `g` to `g * x` for triangular
  -- `x ∈ blockDiagAlg ε`; differentiate in `x`.
  refine .of_E_eq_smul fun a b (h_sign : ε a = ε b) h_le ↦ ?_
  ext g
  show (rightDeriv ε ℂ (single a b 1) l.dsCoeffSmooth).val g =
    (if a = b then (l.lowestKType a : ℂ) else 0) * l.dsCoeff g
  let F (y : Matrix n n ℂ) : ℂ := (-l).dsCoeff y⁻¹
  have h_ext (u : USign ε) : F u = l.dsCoeff u := by simpa [F] using dsCoeff_inv hg.neg u
  have h_diff : DifferentiableAt ℂ F g :=
    (((-l).analyticAt_dsCoeff g⁻¹).comp_of_eq (analyticAt_matrix_inv g.1.det_ne_zero)
      (by simp)).differentiableAt
  have h_equiv : ∀ᶠ y in nhds (g : Matrix n n ℂ), ∀ x ∈ blockDiagAlg ε, IsBorelMatrix (-l) x →
      y = g * x → F y = diagChar l.lowestKType x * F g :=
    .of_forall <| by simp +contextual [F, dsCoeff_neg_mul_borel_inv hg g]
  rw [rightDeriv_apply_eq_of_hasFDerivAt h_diff.hasFDerivAt h_ext, ← h_ext]
  exact fderiv_eq_of_borel_equivariant ε h_diff.hasFDerivAt h_le h_sign (g * ·) h_equiv
    fun t ↦ by simp [mul_add, -smul_single]

/-! ### Smearing -/

variable [Nonempty n]

namespace HCParam.HasLargeGap

/-! ### Decay, integrability and the product formula -/

/-! ### The model in `L²` -/

/-- The linear map from U(𝔤)c_λ to L²(U(diag ε)) sending a function f to √(deg_λ)·f. -/
def toL2 (hg : l.HasLargeGap A) : l.DsModule →ₗ[ℂ] USign ε →₂[volume] ℂ :=
  √l.formalDegree •
    IsLinearMap.mk' (R := ℂ) (fun f : l.DsModule ↦ (hg.memLp f).toLp) ⟨by tauto, by tauto⟩

omit [Nonempty n] in
/-- For square integrable functions `w` and `z` on `U(diag ε)`, the inner product in `L²` of `w`
with the right translate of `z` by `x` is `∫ g, z (g * x) * conj (w g)`. -/
theorem _root_.GRHReadable.New.inner_toLp_rightRegularL2_toLp {w z : USign ε → ℂ} (hw : MemLp w 2)
    (hz : MemLp z 2) (x : USign ε) :
    ⟪hw.toLp w, rightRegularL2 x (hz.toLp z)⟫_ℂ = ∫ g : USign ε, z (g * x) * conj (w g) :=
  integral_congr_ae (hw.coeFn_toLp.comp₂ _ (AEEqFun.coeFn_mk ..))

/-- The matrix coefficient of right translation by `x` between the images in `L²` of two functions
`y`, `z` of `U(𝔤) c_λ` is the formal degree times `∫ g, z (g * x) * conj (y g)`. -/
theorem inner_toL2_rightRegularL2 (hg : l.HasLargeGap A) (y z : l.DsModule) (x : USign ε) :
    ⟪hg.toL2 y, rightRegularL2 x (hg.toL2 z)⟫_ℂ =
      l.formalDegree * ∫ g : USign ε, z.val.val (g * x) * conj (y.val.val g) := by
  simp [toL2, inner_smul_left_eq_smul, inner_toLp_rightRegularL2_toLp, smul_smul, ← real_smul,
    inner_smul_right_eq_smul, le_of_lt]

/-- The orbit map `g ↦ R(g) c_λ` of the image of the generator in `L²` is continuous, where `R` is
right translation. -/
theorem continuous_rightRegularL2_toL2_dsGenerator (hg : l.HasLargeGap A) :
    Continuous fun g : USign ε ↦ rightRegularL2 g (hg.toL2 l.dsGenerator) :=
  isUnitaryRep_rightRegularL2.continuous _

/-- The inner product of `w` in `L²` with the smearing of the orbit map `g ↦ R(g) c_λ` by a bump
function `α` may be taken under the integral sign. -/
theorem inner_smear_rightRegularL2_toL2_dsGenerator (hg : l.HasLargeGap A)
    (w : USign ε →₂[volume] ℂ) (α : Bumps ε) (g : USign ε) :
    ⟪w, smear (fun x : USign ε ↦ rightRegularL2 x (hg.toL2 l.dsGenerator))
        hg.continuous_rightRegularL2_toL2_dsGenerator α g⟫_ℂ =
      ∫ u : USign ε, ⟪w, α.val.val u⁻¹ • rightRegularL2 (g * u) (hg.toL2 l.dsGenerator)⟫_ℂ :=
  (integral_inner (integrable_bump_inv_smul _ α
    (hg.continuous_rightRegularL2_toL2_dsGenerator.comp (continuous_const_mul g))) w).symm

/-- If the function `y` of `U(𝔤) c_λ` is the smearing of `c_λ` by a bump function `α`, then its
right translate by `g` in `L²` is `∫ x, α x⁻¹ • R(g x) c_λ`, the smearing by `α` of the orbit map
of `c_λ`. -/
theorem rightRegularL2_toL2_eq_smear (hg : l.HasLargeGap A) {y : l.DsModule} {α : Bumps ε}
    (hα : (smear l.dsCoeffSmooth.val) α = y.val) (g : USign ε) :
    rightRegularL2 g (hg.toL2 y) =
      smear (fun x : USign ε ↦ rightRegularL2 x (hg.toL2 l.dsGenerator))
        hg.continuous_rightRegularL2_toL2_dsGenerator α g := by
  -- Test against simple functions `w`, which are dense, and exchange the two integrals.
  refine (simpleFunc.denseRange (by simp)).eq_of_inner_right ℂ fun w ↦ ?_
  have hw : Integrable (toSimpleFunc w) :=
    (SimpleFunc.memLp_iff_integrable two_ne_zero nofun).1 (simpleFunc.memLp w)
  have h_swap : ∫ x : USign ε, conj (toSimpleFunc w x) *
        ∫ u : USign ε, α.val.val u⁻¹ * l.dsCoeff (x * g * u :) =
      ∫ u : USign ε, α.val.val u⁻¹ *
        ∫ x : USign ε, conj (toSimpleFunc w x) * l.dsCoeff (x * g * u :) := by
    simpa using (integral_conv (· * g) (hw.inner_const 1) (integrable_bump_inv_smul 1 α)
      (.of_continuous ⟨1, norm_dsCoeff_le_one hg⟩)).1
  rw [hg.inner_smear_rightRegularL2_toL2_dsGenerator, ← toLp_toSimpleFunc w]
  simpa [toL2, inner_toLp_rightRegularL2_toLp, -map_mul, ← hα, mul_left_comm, mul_comm,
    inner_smul_right_eq_smul, mul_assoc, integral_const_mul, ne_of_gt] using h_swap

/-- The action `dsAction` of `gl n` on `U(𝔤) c_λ` is the derivative, along `toL2`, of right
translation on `L²`. -/
theorem isDerivedAction_toL2 (hg : l.HasLargeGap A) :
    IsDerivedAction rightRegularL2 hg.toL2 l.dsAction := by
  -- `v` is a smearing of `c_λ` by some `β`, and `Y v` is the smearing by the derivative of `β`.
  intro Y v
  obtain ⟨β, hβ⟩ := exists_smear_dsCoeffSmooth_eq hg v
  have hYβ : (smear l.dsCoeffSmooth.val) (bumpDeriv Y β) = (l.dsAction Y v).val :=
    rightDeriv_smear _ _ hβ Y
  simpa [hg.rightRegularL2_toL2_eq_smear hβ, ↓← hg.rightRegularL2_toL2_eq_smear hYβ] using
    hasDerivAt_smear _ β hg.continuous_rightRegularL2_toL2_dsGenerator (hasDerivAt_expU Y 1 0)

end HCParam.HasLargeGap

end New

end SchurOrthogonality

/-!
## Lipschitz and tail bounds for c_λ

* `New.norm_dsCoeff_sub_le`: the Lipschitz bound for `c_λ` under right translation.
* `New.measure_ball_le_integral_dsCoeff`: since `‖c_λ‖ ≥ 1 / 2` on a small ball about `1`
  (`New.half_le_norm_dsCoeff`), a covering argument bounds the measure of a ball of radius `r` in
  terms of `∫ ‖c_λ‖ ^ 2`, on any group with a homomorphism to `New.USign ε`.
* `New.integral_formalDegree_mul_two_div_norm_pow_le`: the resulting bound for the integral of
  `l.formalDegree * (2 / ‖g‖) ^ c`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.KernelFixes
attribute [-instance] _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The idempotent e_λ, the operator π(e_λ), and rigidity of highest vectors of type Λ

The file studies the function `e_λ = New.HCParam.dsKernel l = deg_λ · conj c_λ` on `U(diag ε)`,
where `l = 2λ`, and the operator `π(f) = New.integratedRep π f = ∫ f(g) π(g) dg`. In the main
results `λ` has gap `500 n³ + A` (`New.HCParam.HasLargeGap`), `π` has growth `‖g‖ ^ A` and an
invariant positive definite sesquilinear form `B` on `X` (`New.IsUnitaryRep`), and the `gl n`-module
`ρ` on a complex space `M` is its derivative along a linear map `ι : M → X` (`New.IsDerivedAction`).

* `New.coeff_eq_dsCoeff_of_isKHighest` (rigidity): a `K`-highest vector `x` of weight
  `Λ = New.HCParam.lowestKType l` with Casimir value at least
  `κ_λ = New.HCParam.casimirValue l = |λ|² − |ρ|²` (ρ here the half-sum of positive roots) has the
  matrix coefficient `B x (π g x) = B x x c_λ(g)`.
* `New.integratedRep_fix_of_isKHighest`: if `‖g‖ ^ A f` is integrable and `f * e_λ = e_λ`, then
  `π(f)` fixes such a vector.
* `New.exists_integration_by_parts`, `New.integratedRep_dsKernel_casimir`: integration by parts, and
  `π(e_λ) Ω = κ_λ π(e_λ)`.
* `New.re_integratedRep_dsKernel_pos`, `New.integratedRep_eq_zero_of_notMem_rootCone`: a condition
  under which `π(e_λ)` does not kill a vector, and one under which it does.
* `New.HCParam.HasLargeGap.isIdempotentKernel_dsKernel`,
  `New.HCParam.HasLargeGap.exists_bump_conv_dsKernel`: `e_λ` is a minimal idempotent, reproduced by
  a bump function.

`ρ.casimirK 1` is the Casimir operator `Ω = ∑ E_ab E_ba` of all of `gl n` (all signs equal).

Notions from other files:
* `New.HCParam.IsKHighest`: `x` is a `K`-highest vector of weight `ν`: each `E a a` acts on it by
  `ν a`, and it is killed by the compact raising operators, the `E a b` with `ε a = ε b` and
  `l b < l a`.
* `New.HCParam.lowestKType`: the integer vector Λ = λ+ρ−2ρ_c for a parameter l = 2λ, the highest
  weight of the lowest K-type.
* `New.HCParam.dsCoeff`, `New.HCParam.DsModule`: The function c_λ, and the module U(𝔤)c_λ it
  generates under right derivatives (action `New.HCParam.dsAction`, generator
  `New.HCParam.dsGenerator`).
* `New.weightMinors`, `New.HCParam.kTypeNormSq`: The coefficient m_ν of a highest vector of weight ν
  (a product of principal minors), and ∫_K |m_ν|².
* `New.HCParam.rootCone`: The cone of the positive roots for the order given by l.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`,
`Lib.DiscreteSeries.Theta.LocalCorrespondence` and `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` for
sources.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Complex _root_.GRHReadable.New.DiscreteSeries _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.GRHReadable.New.GlModule _root_.Submodule _root_.WithLp _root_.GRHReadable.New.HCParam

-- `n` indexes the signs `ε`, `π` is a representation of `U(diag ε)` on `X`, and `f` is a function
-- on `U(diag ε)`
variable {n : Type} [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {A : ℕ} {X : Type*} {l : HCParam (n := n) ε} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (π : USign ε →* X →L[ℂ] X) (f : USign ε → ℂ)

/-! ### The operator `π(f)` -/

variable {π f} [Nonempty n]
  {M Y W : Type*} [AddCommGroup M] [Module ℂ M]
  {B : X →L⋆[ℂ] X →L[ℂ] ℂ} {ι : M →ₗ[ℂ] X} {v : M} {c : ℝ} {ρ : GlModule n M}
  (hu : IsUnitaryRep A π B) [MeasurableSpace W]
  {ν : Measure W} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (hf : Integrable fun g : USign ε ↦ f g * ‖g.val.val‖ ^ A)

attribute [local fun_prop] IsUnitaryRep.continuous

/-- If `f` is integrable for a nonzero measure and its real part is positive everywhere, then the
real part of its integral is positive. -/
theorem re_integral_pos [NeZero ν] {f : W → ℂ} (hf_int : Integrable f ν)
    (hf_pos : ∀ w : W, 0 < re (f w)) :
    0 < (integral ν f).re := by
  refine .trans_eq ?_ (integral_re hf_int)
  refine (integral_pos_iff_support_of_nonneg (fun w ↦ (hf_pos w).le) hf_int.re).2 ?_
  simpa [Function.support_eq_univ fun w : W ↦ (hf_pos w).ne'] using NeZero.ne ν

variable [CompleteSpace X]

/-! ### The kernel `e_λ`, its bump function, and the operator `π(e_λ)` -/

omit [CompleteSpace X] [Nonempty n] in
/-- For `π` as in `New.IsUnitaryRep` with derivative `ρ` along `ι`, the weight `ν` of a `K`-highest
vector `v` with `ι v ≠ 0` is `K`-dominant for the order `-l`: if `ε a = ε b` and `l b < l a`, then
`ν b ≤ ν a`. -/
theorem HCParam.IsKHighest.isKDominant_of_isUnitaryRep (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) {ν : n → ℤ} (hv : l.IsKHighest ρ ν v) (hv_ne : ι v ≠ 0) :
    IsKDominant ε (-l) ν := by
  intro a b h_sign h_lt
  -- the square norm of `ι (E b a v)` is `ν a - ν b` times that of `ι v`
  obtain ⟨H, _, _, j, h_inner, -⟩ := hu.exists_innerProductSpace
  have norm_nonneg : 0 ≤ RCLike.re (B (ι (ρ.E b a v)) (ι (ρ.E b a v))) := by
    simpa only [← h_inner] using inner_self_nonneg
  rw [hd.form_E_eq_sign_mul hu] at norm_nonneg
  have h_comm : ρ.E a b (ρ.E b a v) = ((ν a : ℂ) - ν b) • v := by
    simp_all [ρ.apply_apply_eq_swap_add_bracket, IsKHighest, sub_smul]
  simp_all [hu.pos (ι v) hv_ne]

/-! ### Rigidity of highest vectors -/

omit [Nonempty n] in
/-- Let two `gl n`-modules on inner product spaces have inner products invariant under `𝔲(ε)` and
Casimir operator at least `New.HCParam.casimirValue l` (`New.IsUnitaryCasimirGe`). Then the
componentwise action on their orthogonal direct sum is a `gl n`-module with the same property. -/
theorem IsUnitaryCasimirGe.exists_prodL2 {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {ρ₁ : GlModule n H₁} {ρ₂ : GlModule n H₂} (h₁ : IsUnitaryCasimirGe l ρ₁)
    (h₂ : IsUnitaryCasimirGe l ρ₂) :
    ∃ P : GlModule n (WithLp 2 (H₁ × H₂)),
      (∀ (Y : Matrix n n ℂ) (w : WithLp 2 (H₁ × H₂)), P Y w = toLp 2 (ρ₁ Y w.fst, ρ₂ Y w.snd)) ∧
      IsUnitaryCasimirGe l P := by
  let P : GlModule n (WithLp 2 (H₁ × H₂)) :=
    { ρ := (WithLp.linearEquiv 2 ℂ (H₁ × H₂)).symm.conj.toLinearMap ∘ₗ
        LinearMap.prodMapLinear ℂ H₁ H₂ H₁ H₂ ℂ ∘ₗ ρ₁.ρ.prod ρ₂.ρ
      map_bracket := by simp [DFunLike.ext_iff, map_bracket, WithLp.ext_iff] }
  have P_apply (Y : Matrix n n ℂ) (w : WithLp 2 (H₁ × H₂)) :
      P Y w = toLp 2 (ρ₁ Y w.fst, ρ₂ Y w.snd) := rfl
  -- inner products, square norms and Casimir operators add up over the two components
  refine ⟨P, P_apply, fun a b v w ↦ ?_, fun y ↦ ?_⟩
  · simp [P_apply, h₁.inner_E_left, h₂.inner_E_left, mul_add]
  · have h_casimir : P.casimirK 1 y = toLp 2 (ρ₁.casimirK 1 y.fst, ρ₂.casimirK 1 y.snd) := by
      simp [casimir, P_apply, WithLp.ext_iff, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    rw [h_casimir, prod_norm_sq_eq_of_L2, mul_add, WithLp.prod_inner_apply, add_re]
    exact add_le_add (h₁.casimirValue_mul_le y.fst) (h₂.casimirValue_mul_le y.snd)

attribute [-simp] Complex.coe_smul coe_inner Subtype.forall in
omit [CompleteSpace X] [Nonempty n] in
/-- Let `π` be a representation of `U(diag ε)` on the normed space `X` with `IsUnitaryRep A π B`: it
is strongly continuous with `‖π g‖ ≤ C‖g‖^A`, and `B` is a hermitian, positive definite,
`π`-invariant bounded form. Let `ρ` be the `gl n`-module on `M` that is the derivative of `π` along
`ι`, let `j` carry `B` to the inner product of `H`, and let `ι (Ω v) = c • ι v` with
`Ω = ρ.casimirK 1` and `c ≥ κ_λ = New.HCParam.casimirValue l = |λ|² − |ρ|²`, where `l = 2λ` and this
`ρ` is the half-sum of positive roots, not the module. Then `ρ` descends to a `gl n`-module `σ` on
the range of `j ∘ ι`, compatible with `ρ`, and the submodule generated by `j (ι v)` is as in
`New.IsUnitaryCasimirGe`: its inner product is invariant under `𝔲(ε)` and its Casimir operator is at
least `κ_λ`. -/
theorem exists_isUnitaryCasimirGe_generatedModule (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : X ≃ₗ[ℂ] H) (inner_j : ∀ x y : X, inner ℂ (j x) (j y) = B x y)
    (hv_casimir : ι (ρ.casimirK 1 v) = ofReal c • ι v) (hc_ge : l.casimirValue ≤ c) :
    ∃ σ : GlModule n (j.toLinearMap ∘ₗ ι).range,
      (∀ (Y : Matrix n n ℂ) (w : M), σ Y ((j.toLinearMap ∘ₗ ι).rangeRestrict w) =
        (j.toLinearMap ∘ₗ ι).rangeRestrict (ρ Y w)) ∧
      IsUnitaryCasimirGe l (σ.generatedModule ((j.toLinearMap ∘ₗ ι).rangeRestrict v)) := by
  let jι : M →ₗ[ℂ] H := j.toLinearMap ∘ₗ ι
  let x : jι.range := jι.rangeRestrict v
  have skew (a b : n) (u w : M) :
      B (ι (ρ.E a b u)) (ι w) = (ε a * ε b).val * B (ι u) (ι (ρ.E b a w)) :=
    hd.form_E_eq_sign_mul hu a b u w
  -- by skewness `ρ` keeps the kernel of `ι`, so it descends to a module `σ` on the range
  have h_ker (Y : Matrix n n ℂ) (w : M) (hw : jι w = 0) : jι (ρ Y w) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    nth_rw 1 [apply_eq_sum]
    simp_all [jι]
  obtain ⟨σ, σ_apply⟩ := ρ.exists_action_on_range jι h_ker
  refine ⟨σ, σ_apply, ?_⟩
  change IsUnitaryCasimirGe l (σ.generatedModule x)
  refine ⟨?_, fun y ↦ ?_⟩
  · rintro a b ⟨y, hy⟩ ⟨z, hz⟩
    obtain ⟨u, rfl⟩ := jι.surjective_rangeRestrict y
    obtain ⟨w, rfl⟩ := jι.surjective_rangeRestrict z
    have gen_apply (Y : Matrix n n ℂ) (u : M) (hu_mem : jι.rangeRestrict u ∈ σ.filtration 1 x 0) :
        (σ.generatedModule x Y ⟨jι.rangeRestrict u, hu_mem⟩ : H) = j (ι (ρ Y u)) :=
      congrArg Subtype.val (σ_apply Y u)
    simp [coe_inner, gen_apply, jι, inner_j, skew]
  · -- `Ω` acts on all of the generated module by `c`
    have Ω_x : σ.casimirK 1 x = ofReal c • x := by
      ext
      simpa [x, jι, casimir, σ_apply, ← map_sum] using congrArg j hv_casimir
    grw [hc_ge, casimirK_generatedModule Ω_x]
    simp [sq]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.RealConvolution
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Convolution over real points, cusp kernels, the Petersson product and Poincaré series

Let G = G_∞ × G_f be the adelic unitary group, and let R(α)F(g) = ∫ α(x) F(gx) dx over G_∞ be right
convolution over the real points (`New.realConv`). For integrable α, R(α) preserves bounded
automorphic functions, and convolving with an idempotent kernel e produces forms of type e. The
product of discrete series kernels over the infinite places is a cusp kernel under a gap condition.
For the Petersson product, right translation is unitary, and a cusp kernel e projects every real
translate of a form of type e to a multiple of it. A bounded Poincaré series, projected term by
term, is a form.

## Main definitions and results

* `New.continuous_realConv`, `New.Space.isAutomorphic_realConv`: for integrable α, R(α)F is
  continuous when F is bounded, measurable and has an open level, and it is automorphic and bounded
  when F is also invariant under the rational points.
* `New.Space.exists_form_eq_realConv`: convolving with an idempotent kernel gives a form of type e.
* `New.IsCuspKernel`: minimal idempotents e on G_∞ with a moment of order B + 1 and decay of order
  B, and with α ∗ e = e for some continuous compactly supported α.
* `New.isCuspKernel_typeKernel`: the product kernel `New.typeKernel` over the infinite places is
  such a kernel when the parameters satisfy a gap condition.
* `New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate`: `e` projects
  each real translate of a form to a multiple of the form.
* `New.Space.exists_form_eq_tsum_of_fixesLeft`: if an absolutely bounded sum of measurable functions
  is left invariant under `V.Γ` and has level `K`, projecting each term by R(e) gives a form of type
  `e`; `New.Space.exists_form_eq_tsum` is the case of a sum over `V.Γ` of translates of one
  function. `New.levelSpace (V.formRep e) K` is the space of forms of type `e` fixed by the open
  subgroup `K` of the finite points.

Notions from other files:
* `New.Space.IsAutomorphic`: continuous, left invariant under the rational points `V.Γ`, and right
  invariant under some open subgroup of G_f.
* `New.HCParam.dsKernel`: for a parameter l = 2λ, the function e_λ on U(diag s), the formal degree
  times the conjugate of the discrete series coefficient c_λ (`New.HCParam.dsCoeff`).
* `New.IsIdempotentKernel` (part of `New.IsCuspKernel`): e is continuous and integrable, e(g⁻¹) is
  the conjugate of e(g), e(1) ≠ 0, and ∫ e(z)e(x⁻¹z⁻¹y) dz = e(x⁻¹)e(y)/e(1).
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.quotMeasure`: the measure on `G` that computes integrals over `Γ \ G`.

## Relation to the literature

Known result: convolution over real points, cusp kernels, the Petersson product and Poincaré series
projected to forms, from the theory of cusp forms. For sources see
`Lib.Adelic.AutomorphicForms.Cuspidality`.
-/

/-! ## Convolution over the real points; cusp kernels -/

section RealConvolution

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.L2Operator _root_.CompactlySupported _root_.Asymptotics

namespace New

variable {E n : Type _} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F : G E s → ℂ} {α : GInf E s → ℂ}

/-- For a bump function α_w on U(diag s) at each infinite place w, the product x ↦ ∏_w α_w(x_w⁻¹),
as a continuous compactly supported function on G_∞. -/
noncomputable def bumpProduct (α : NumberField.InfinitePlace E → DiscreteSeries.Bumps s) :
    C_c(GInf E s, ℂ) where
  toFun x := ∏ w : NumberField.InfinitePlace E, (α w).val.val (x w)⁻¹
  continuous_toFun := by fun_prop
  hasCompactSupport' := HasCompactSupport.intro (isCompact_univ_pi fun w ↦ (α w).2.inv) (by
    grind [prod_eq_zero_iff, image_eq_zero_of_notMem_tsupport, Set.mem_inv])

end New

end RealConvolution

/-!
## The Petersson product under translation and convolution

The product `New.Space.petersson F F'` is the integral of `conj F * F'` over `Γ \ G`. A form of type
`e` (`New.Space.IsForm`) is a bounded automorphic function fixed by `realConv e` when `e` is
integrable.

In `New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate` and
`New.Space.IsForm.petersson_realConv_realConv`, `e` is taken to be a cusp kernel
(`New.IsCuspKernel`), though of its properties only those of an idempotent kernel are used.
-/

/-! ## Poincaré series projected to forms -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.Grading
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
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

section Grading

open _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {R X X' ι ι' : Type*} {s s' : ℕ} [CommRing R]
  {E : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  (e' : X' ⊕ Fin s' ≃ ι') (e : X ⊕ Fin s ≃ ι) {ε : ι → ℤˣ} {N : E} (V : Space E ι ε)

namespace Grading

variable {V} (Y : Grading V N X s)

/-- The rational points of U(V) that lie in the Bessel (Fourier–Jacobi) subgroup of the grading
Y. -/
abbrev ratBessel : Subgroup (G E ε) := V.Γ ⊓ Y.besselGroup

end Grading

end New

end Grading

/-!
## Degrees of matrices and entrywise membership in the subgroups

* `New.HasDegreeGe`: a matrix raises weights by at least `d`; degrees add (`New.HasDegreeGe.mul`).
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space

variable {E : Type*} [Field E] [CMType E] {ι X : Type _} [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)
  {ι' : Type*} [Fintype ι']

/-! ### Degrees and rational coordinates -/

/-- An adelic point lies in the group `V.Γ` of rational points if and only if all entries of its
matrix in rational coordinates come from `E` under the diagonal embedding `New.toAdele`. -/
lemma Space.mem_Gamma_iff_ratCoordMatrix {g : G E ε} :
    g ∈ V.Γ ↔ ∀ i k : ι, V.ratCoordMatrix g i k ∈ toAdele.range :=
  mem_Gamma_iff_range _

namespace Grading

/-! ### The unipotent and Bessel subgroups -/

attribute [local simp] _root_.GRHReadable.New.Grading.mem_besselGroup_iff_sub_one
/-- Let `Y` present the hermitian space `V` over the CM field `E` as `X ⊕ J_s`. For every element
`a` of the adelic unitary group of the standard definite space on `X`, its image under `Y.inclX`
(acting on `X` and fixing the string vectors) lies in the Bessel (Fourier–Jacobi) subgroup
`Y.besselGroup` of the adelic unitary group of `V`. -/
lemma inclX_mem_besselGroup (a : G E 1) : Y.inclX a ∈ Y.besselGroup := by
  simp [reindex_equiv Y.indexEquiv, ratCoordMatrix_inclX, Matrix.one_apply]

end Grading

end New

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

lemma besselProj_inclX (a : G E (1 : X → ℤˣ)) :
    Y.besselProj ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ = a :=
  (stdSpace E X).isEmbedding_ratCoordMatrix.injective <| by
    simp [adeleMatrix_besselProj, ← ext_iff, ratCoordMatrix_inclX]

/-- An element of the Bessel group lies in the unipotent group if and only if its projection to U(X)
is trivial. -/
lemma mem_unipotent_iff_besselProj_eq_one (r : Y.besselGroup) :
    (r : G E ε) ∈ Y.unipotent ↔ Y.besselProj r = 1 := by
  -- Off the `X`-block, the conditions for the unipotent and the Bessel group are the same.
  have hr := Y.mem_besselGroup_iff.1 r.2
  rw [← (stdSpace E X).isEmbedding_ratCoordMatrix.injective.eq_iff]
  simp_all [adeleMatrix_besselProj, ← ext_iff, reindex_equiv Y.indexEquiv, HasDegreeGe,
    Matrix.one_apply,
    sub_eq_zero]

/-- An element `r` of the Bessel group agrees with the embedding of its projection to U(X) up to a
unipotent factor on the left. -/
lemma mul_inv_inclX_besselProj_mem_unipotent (r : Y.besselGroup) :
    (r : G E ε) * (Y.inclX (Y.besselProj r))⁻¹ ∈ Y.unipotent := by
  let a : Y.besselGroup := ⟨Y.inclX (Y.besselProj r), Y.inclX_mem_besselGroup _⟩
  exact (Y.mem_unipotent_iff_besselProj_eq_one (r * a⁻¹)).2 <| by simp [a, besselProj_inclX]

lemma besselProj_mem_Gamma {r : Y.besselGroup} (hr : (r : G E ε) ∈ V.Γ) :
    Y.besselProj r ∈ (stdSpace E X).Γ := by
  rw [mem_Gamma_iff_ratCoordMatrix] at hr ⊢
  exact fun x y ↦ by
    simpa [adeleMatrix_besselProj] using hr (Y.indexEquiv (Sum.inl x)) (Y.indexEquiv (Sum.inl y))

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

section FiniteBesselGroup

open _root_.GRHReadable.Matrix _root_.Matrix _root_.RingHom _root_.GRHReadable.New _root_.GRHReadable.New.Space

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

namespace New.Space

lemma ratCoordMatrix_eq (g : G E ε) : V.ratCoordMatrix g = V.x * g.adeleMatrix * V.x⁻¹ := rfl

end New.Space

end FiniteBesselGroup

/-!
## c_λ on U(J) through a frame

The matrix coefficient c_λ = `New.HCParam.dsCoeff` (`l = 2λ`) of a discrete series is defined on
the unitary group `New.USign ε` of the diagonal form with signs `ε`. Let `J` be a hermitian
involution and `p` a frame (`New.DiscreteSeries.SignFrame J ε`), that is, an invertible matrix with
`pᴴ J p = diag ε`.
-/

/-! ## Degree of T, invariance under the Bessel subgroups, and T†T -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Field.WeilData
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weil data of the CM field E = K(ζ) and the number s₀

Let `K = ℚ(√-d) ⊆ ℂ` and `E = P.E s = K(ζ)`, with `ζ` a primitive root of unity of order `q₁`;
`star` is complex conjugation on `E`. The infinite places `v` of `E` form a group isomorphic to
`Gal(E/K)` and to `(ℤ/q₁)ˣ`, and `v • w` is the pullback of a finite place `w` along the
automorphism `P.galOfPlace s v`. This file describes the places of `E` above a prime
`p ≡ 1` mod `q₁ d` and builds the Weil data of `E`. From the idele α of these data it defines the
number s₀ = `New.Parameters.vacuumRoot`, a root of `(chiFin α)⁻¹`, and computes the absolute
values of its conjugates over `K`.

## Main definitions and results

* `New.Parameters.q_eq_of_modEq_one`, `New.Parameters.nonempty_infinitePlace_equiv_finPlace`: for
  `p ≡ 1` mod `q₁ d` the places above `p` have norm `p`. If `a ∈ 𝓞 E` has `a ā = p c` with `c : ℕ`
  prime to `p`, those that divide `a` are in bijection with the infinite places.
* `New.Parameters.α`: the idele with component 1/P'(ζ) at the places that divide
  `New.Parameters.betaKInE` and 1 elsewhere.
* `New.Parameters.instWeilDataE`: the Weil data, with ȷ = −1/√−d.
* `New.Parameters.norm_gal_vacuumRoot`: for every automorphism `σ` of `ℂ` over `K`, ‖σ s₀‖ ^ 2 is
  the root discriminant of `E` divided by `√d`.

Notions from other files:
* `New.Parameters`: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`; `New.Parameters.q₁` is `3 ^ c * 2 ^ s * q₀`, with `c = ⌊log₃ s⌋ + 5`.
* `New.Parameters.Φ`: `P.Φ s` is the group of infinite places of `E`. It is distinct from the bare
  `Φ` of the CM type of `E` (`New.CMType`): `Φ v : E →+* ℂ` is the embedding over `K` inducing `v`.
* `New.WeilData`: an imaginary element ȷ, a finite idele α and a splitting character υ.
* `New.chiFin`: the character x ↦ υ(x)|x|^(−1/2) of the finite ideles of `E`, x being extended by
  1 at infinity.
* `New.Parameters.relDifferentGen`: P'(ζ), the value at `ζ` of the derivative of the cyclotomic
  polynomial of order `q₁`; it generates the different of `E/K`.
-/

noncomputable section

namespace New.Parameters

/-!
## Places above a prime congruent to `1` modulo `q₁ d`

Such a prime `p` has trivial Frobenius element.
-/

section SplitPrimes

open _root_.NumberField _root_.IsDedekindDomain _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal

variable {P : Parameters} {s p : ℕ} [hp : Fact p.Prime]

/-- Let `E = P.E s`, the field generated over `K = ℚ(√-d)` by a primitive `P.q₁ s`-th root of unity.
Let `p ≡ 1` modulo `P.q₁ s * P.d` be prime. Let `a` in `𝓞 E` satisfy `a * star a = p * c`, with `c`
a natural number prime to `p`. A finite place `w` of `E` above `p` that divides `a` divides it
exactly once: `w.intValuation a = exp (-1)`. -/
lemma intValuation_eq_of_mul_star {w : FinPlace (P.E s)} (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d])
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) {a : 𝓞 (P.E s)} {c : ℕ}
    (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) (ha_mem : a ∈ w.asIdeal) :
    w.intValuation a = WithZero.exp (-1) := by
  -- in `a * star a = p * c`, both `star a` and `c` are units at `w`
  have val_star : w.intValuation (star a) = 1 := by
    rwa [intValuation_eq_one_iff, star_mem_iff_notMem hp_mod hp_mem h_norm h_coprime, not_not]
  have val_c : w.intValuation c = 1 :=
    intValuation_eq_one_iff.2 (w.isPrime.notMem_of_isCoprime_of_mem h_coprime.cast hp_mem)
  calc w.intValuation a = w.intValuation (a * star a) := by simp [val_star]
    _ = w.intValuation p := by simp [h_norm, val_c]
    _ = WithZero.exp (-1) := intValuation_natCast_eq_exp_neg_one hp_mem
      (not_dvd_q₁_mul_d_of_modEq_one hp_mod)

end SplitPrimes

end New.Parameters

/-!
## The idele α and the Weil data of E

* `New.Parameters.v_alpha_mul_star_mul_relDifferentGen`: α·ᾱ·P'(ζ) is a unit at every finite place.
-/

/-!
## The number s₀ and the absolute values of its conjugates

The number s₀ = `New.Parameters.vacuumRoot` is the principal `f`-th root of `(chiFin α)⁻¹`, where
`f` is the number of infinite places of `E`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Lattices.Heights
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The height of a family over all places: products, monotonicity and the product formula

A height for families of complex numbers indexed by the pairs `ι` of a prime `l` and an isomorphism
`ℂ ≃+* ℚ̄_l` (`New.PrimePadicIso`).

* `New.HeightLe c y`: for some multiplier `H ≠ 0` and some `h l ≥ 0`, the conjugates of `H` are
  bounded by `exp α`, the numbers `H * y ι` are bounded `l`-adically by `l ^ h l`, and
  `α + ∑ h l * log l ≤ c` over every finite set of primes.
* `New.HeightLe.of_mul_le`, `New.HeightLe.of_le`, `New.HeightLe.mono`, `New.HeightLe.mul`,
  `New.HeightLe.prod`, `New.HeightLe.pow`: the calculus of heights.
* `New.HeightLe.nonneg_of_one`: the constant family `1` has height at least `0`, by the product
  formula (`New.log_product_formula`) for the norm of `H`. `New.HeightLe.neg_le_of_norm_map_le` is
  the form for a number `z ≠ 0`.

## Relation to the literature

The multiplier H, and so the bound at infinity, does not depend on ι, while y ι may; so each prime
may use its own twist. Related work: Gaudron, Pentes des fibrés vectoriels adéliques sur un corps
global, 2006; Bombieri–Gubler, Heights in Diophantine Geometry, ch. 1, 2006.
-/

open _root_.Algebra _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.IntermediateField _root_.IntermediateField.AdjoinSimple _root_.Padic _root_.PadicAlgCl

namespace New

/-- A prime `l` together with an isomorphism of `ℂ` with the algebraic closure `ℚ̄_l` of `ℚ_l`. -/
structure PrimePadicIso : Type where
  /-- The prime `l`. -/
  prime : Nat.Primes
  /-- The isomorphism `ℂ ≃+* ℚ̄_l`. -/
  iso : ℂ ≃+* PadicAlgCl prime

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Setup
attribute [-instance] _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-! ### Boxes, Bessel kernels, dimensions and second moments -/

/-! ### The standing hypotheses -/

/-! ### Discreteness, cutoffs and amplitudes -/

/-! ### Scales, Gram matrices and the covolume -/

/-! ### The level as a unit, and conditions on reductions and on sets of terms -/

export IsAdmissible (one_le_abs_realM abs_realM_le N_le)

end Filling

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.BesselLevelStructure
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IsHermitianUnit end GRHReadable.New.Floors.IsHermitianUnit
namespace GRHReadable.New.intGL end GRHReadable.New.intGL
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

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.Prod _root_.GRHReadable.New.Floors.FloorGroups

variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} {S : Filling E 𝔰} {R R' : Type} [CommRing R] [CommRing R']

attribute [local aesop simp] selfDualChar ideleM splitGram middleGram latticeMiddleGram
  besselLatticeBasis BesselIndex.level

/-! ### Change of ring and of basis in the Bessel groups -/

/-- For a class `c`, let h be the image under `toBesselH` of the chosen element `c.out` of the
double coset `c`, in rational coordinates. This is the finite adelic matrix h · `S.latticeBasis`.
Its columns form a basis of hΛ₀, where Λ₀ is the lattice spanned by the columns of
`S.latticeBasis`. -/
noncomputable def classBasis (c : S.Classes) : GL 𝔰.BesselIndex (𝔸f E) :=
  (toBesselH 𝔰 (S.N : 𝔸f E) c.out).val * S.latticeBasis

lemma classBasis_eq_latticeBasis_mul_classRep (c : S.Classes) :
    classBasis c = S.latticeBasis * (S.classRep c).val := by
  simp [classBasis, classRep, inclHFin, toLatticeBasis, mul_assoc]

/-- The matrix of `S.translateByClassReps c c' γ` is `B_c⁻¹ γ B_c'`, with `B_c = classBasis c`. -/
lemma coe_translateByClassReps (c c' : S.Classes) (γ : S.G E) :
    (S.translateByClassReps c c' γ).val =
      (classBasis c)⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) γ.val * classBasis c' := by
  simp only [classBasis_eq_latticeBasis_mul_classRep, translateByClassReps, Subgroup.coe_mul,
    InvMemClass.coe_inv, coe_ratToFin, _root_.mul_inv_rev, mul_assoc]

/-! ### The unipotent transformation law -/

end New.Filling

/-!
## Unimodularity of the lattice form and Eichler maps in 𝖴

Matrix computations for the form `T.splitGram` of `ϱ` hyperbolic planes and a middle space with Gram
matrix `T`, over a commutative ring with involution.

The basis is `e₁, …, e_ϱ`, a basis of the middle space ending in `z`, and `e*₁, …, e*_ϱ`. The frame
is `f = (e₁, …, e_ϱ, z)`, and `h(x, y)` is `xᴴ J y`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.GRHReadable.New.Floors _root_.GRHReadable.Finset _root_.Finset

-- `Type _`: the universe is `0` in the statements about `simpleRootSum`, arbitrary in the others.
variable {A : Type _} [CommRing A]
  {R : Subring A} {𝔰 : Shape} {T : Shape.Form 𝔰 A}

/-- Let `R` be a subring of `A` and let `N ∈ R` be fixed by the involution. Then
`latticeMiddleGram 𝔰 N`, the Gram matrix of the middle space `X₀ ⊕ A z` in the lattice basis, is
hermitian and lies in `GL(R)`. -/
lemma isUnimodular_latticeMiddleGram [StarRing A] (𝔰 : Shape) {N : A} (hN : N ∈ R ∧ star N = N) :
    IsUnimodular R (latticeMiddleGram 𝔰 N) := by
  -- the inverse is the same matrix for `N = 0` with `N` put at the diagonal place `(k₀, k₀)`
  let inv : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex A :=
    latticeMiddleGram 𝔰 0 + diagonal (Pi.single (inl 𝔰.k₀) N)
  have h_inv : latticeMiddleGram 𝔰 N * inv = 1 := by
    aesop (add simp [inv, latticeMiddleGram, mul_apply, diagonal, Matrix.one_apply])
  -- hermitian, as `N` is fixed by `star`; the entries of both matrices are `0`, `±1`, `±N`
  have h_herm : (latticeMiddleGram 𝔰 N)ᴴ = latticeMiddleGram 𝔰 N := by
    aesop (add simp [latticeMiddleGram, diagonal])
  have h_mem (a b : 𝔰.MiddleIndex) : latticeMiddleGram 𝔰 N a b ∈ R ∧ inv a b ∈ R := by
    aesop (add simp [inv, latticeMiddleGram, diagonal])
  let u : GL 𝔰.MiddleIndex A := ⟨latticeMiddleGram 𝔰 N, inv, h_inv, mul_eq_one_comm.1 h_inv⟩
  exact ⟨h_herm, u, mem_intGL.2 ⟨fun a b ↦ (h_mem a b).1, fun a b ↦ (h_mem a b).2⟩, rfl⟩

end New

/-!
## The idele M, the self-dual character and the level subgroup K(M)

The global data `S` are translated into the terms of the abstract local theory over the pair
`Ô E ⊆ 𝔸f E` of integral and all finite adeles.
-/

namespace New.Filling

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.New.intGL _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.IsHermitianUnit

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) {F : Type} [CommRing F]

/-- The middle block `S.latticeMiddle F` of the form in the lattice basis, over a ring `F` with
involution, is hermitian and lies in `GL(R)` for every subring `R` of `F`. -/
lemma isUnimodular_latticeMiddle [StarRing F] {R : Subring F} :
    IsUnimodular R (S.latticeMiddle F) := by
  simp [isUnimodular_latticeMiddleGram]

instance instIsHermitianUnitMiddleIndexLatticeMiddle [StarRing F] : IsHermitianUnit (S.latticeMiddle F) := by
  obtain ⟨h_herm, u, -, hu⟩ : IsUnimodular ⊤ (S.latticeMiddle F) := S.isUnimodular_latticeMiddle
  exact ⟨h_herm, u, hu⟩

/-- The Gram matrix of the whole form in the lattice basis is symmetric. -/
lemma transpose_splitGram : (S.latticeMiddle F).splitGramᵀ = (S.latticeMiddle F).splitGram := by
  -- For the trivial involution on `F`, hermitian means symmetric.
  let : StarRing F := starRingOfComm
  exact (conjTranspose_eq : (S.latticeMiddle F).splitGramᴴ = (S.latticeMiddle F).splitGram)

/-- The inverse adjoint s ↦ J⁻¹s⁻ᵀJ, an automorphism of the general linear group over F; J is the
Gram matrix in the lattice basis. -/
def invAdjoint : MulAut (Matrix 𝔰.BesselIndex 𝔰.BesselIndex F)ˣ :=
  letI : StarRing F := starRingOfComm
  MulAut.conj (isUnit (J := (S.latticeMiddle F).splitGram)).unit⁻¹ * invTransposeGL

/-- The automorphism s ↦ J⁻¹s⁻ᵀJ of the general linear group over F if b is true, else the
identity; J is the Gram matrix in the lattice basis. -/
def idOrInvAdjoint (b : Bool) : MulAut (Matrix 𝔰.BesselIndex 𝔰.BesselIndex F)ˣ :=
  if b then S.invAdjoint else 1

lemma idOrInvAdjoint_true : S.idOrInvAdjoint (F := F) true = S.invAdjoint := rfl

/-- For a chosen place w, of norm p₀ or p₁, and a Boolean, the ring homomorphism from the integral
finite adeles to the residue field at w: reduction modulo w, preceded by conjugation if the Boolean
is true. -/
def reduceAboveM (x : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    Ô E →+* ResField (x.1.snd : FinPlace E) :=
  if x.2 then (reduceAt (x.1.snd : FinPlace E)).comp (starRingEnd (Ô E))
  else reduceAt (x.1.snd : FinPlace E)

lemma reduceAboveM_false (p : Σ i : Fin 2, S.chosenPlaces i) :
    S.reduceAboveM (p, false) = reduceAt (p.snd : FinPlace E) := rfl

lemma reduceAboveM_true (p : Σ i : Fin 2, S.chosenPlaces i) :
    S.reduceAboveM (p, true) = (reduceAt (p.snd : FinPlace E)).comp (starRingEnd (Ô E)) := rfl

/-- Every element of `S.latticeStabilizer`, the group of integral finite adelic isometries, is the
image of a unitary matrix over the ring `Ô E` of integral finite adeles. -/
lemma exists_map_eq_of_mem_latticeStabilizer {k : S.GFin} (hk : k ∈ S.latticeStabilizer) :
    ∃ g : (S.latticeMiddle (Ô E)).G,
      U.map (Ô E).subtype coe_star_Ô (S.map_splitGram_latticeMiddle (Ô E).subtype) g = k := by
  obtain ⟨k₀, hk₀⟩ :
      ∃ k₀ : GL 𝔰.BesselIndex (Ô E), GeneralLinearGroup.map (Ô E).subtype k₀ = k := hk
  obtain ⟨g, -, hg⟩ := U.mem_range_map coe_star_Ô (Ô E).subtype_injective isUnit
    (S.map_splitGram_latticeMiddle (Ô E).subtype) (congrArg Units.val hk₀)
  exact ⟨g, hg⟩

/-- Let `k` be an integral finite adelic isometry, `i : Fin 2`, `w` a place in `S.chosenPlaces i`
and `b` a Boolean. The image of `k` under `S.reduceAboveM (⟨i, w⟩, b)`, applied entrywise by
`intGL.map`, is `S.idOrInvAdjoint b` applied to the reduction `S.reduction k i w` of `k` at `w`. -/
lemma intGL_map_reduceAboveM (k : S.latticeStabilizer) (i : Fin 2) (w : S.chosenPlaces i)
    (b : Bool) :
    intGL.map (S.reduceAboveM (⟨i, w⟩, b)) ⟨k, k.2⟩ = S.idOrInvAdjoint b (S.reduction k i w) := by
  cases b
  · rfl
  obtain ⟨k, hk⟩ := k
  obtain ⟨g, rfl⟩ := S.exists_map_eq_of_mem_latticeStabilizer hk
  set k : S.latticeStabilizer :=
    ⟨U.map (Ô E).subtype coe_star_Ô (S.map_splitGram_latticeMiddle (Ô E).subtype) g, hk⟩
  let A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E) := g
  let A_inv : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E) := (g⁻¹ : (S.latticeMiddle (Ô E)).G)
  let p : FinPlace E := w
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p) :=
    (S.latticeMiddle (ResField p)).splitGram
  -- Transpose `Aᴴ J = J A⁻¹` and reduce it modulo `w`; the Gram matrix `J` is symmetric.
  have h_unitary : J * Aᴴᵀ.map (reduceAt p) = A_invᵀ.map (reduceAt p) * J := by
    have h_form : (Aᴴ * (S.latticeMiddle (Ô E)).splitGram)ᵀ.map (reduceAt p) =
        ((S.latticeMiddle (Ô E)).splitGram * A_inv)ᵀ.map (reduceAt p) := by
      rw [U.form_mul_inv_eq]
    simpa only [transpose_mul, Matrix.map_mul, transpose_splitGram, map_splitGram_latticeMiddle]
      using h_form
  have h_conj : (intGL.map (S.reduceAboveM (⟨i, w⟩, true)) ⟨k, k.2⟩).val =
      Aᴴᵀ.map (reduceAt p) := rfl
  have h_inv : (invTransposeGL (S.reduction k i w)).val = A_invᵀ.map (reduceAt p) := rfl
  rw [idOrInvAdjoint_true, invAdjoint, MulAut.mul_apply, MulAut.conj_apply, inv_inv, mul_assoc,
    eq_inv_mul_iff_mul_eq, Units.ext_iff]
  -- both sides are now the products in `h_unitary`
  simpa only [Units.val_mul, h_conj, h_inv, IsUnit.unit_spec] using h_unitary

lemma ideleM_val : S.ideleM.val = S.M := by simp [ideleM]

lemma ideleM_mem : (S.ideleM : 𝔸f E) ∈ Ô E := by simp [ideleM, mul_mem]

/-- For an integral finite adele `r` and the level `M`, seen as the idele `S.ideleM`, the adele
`M⁻¹ r` is integral iff `r` and its conjugate reduce to `0` at every chosen place; these reductions
are the maps `S.reduceAboveM x`. -/
lemma inv_ideleM_smul_mem_iff (r : Ô E) :
    S.ideleM⁻¹ • (r : 𝔸f E) ∈ Ô E ↔
      ∀ x : ((i : Fin 2) × S.chosenPlaces i) × Bool, S.reduceAboveM x r = 0 := by
  -- `M⁻¹ r` is integral iff `M` divides `r` in `Ô E`, and `M_dvd_iff` describes this by the places.
  have h_coe : ((S.levelPrime 0 * S.levelPrime 1 : ℕ) : Ô E) = (S.ideleM : 𝔸f E) := by
    simp [ideleM_val, -Nat.cast_mul]
  have h_dvd : S.ideleM⁻¹ • (r : 𝔸f E) ∈ Ô E ↔
      ((S.levelPrime 0 * S.levelPrime 1 : ℕ) : Ô E) ∣ r := by
    simp only [dvd_def, Subtype.ext_iff, MulMemClass.coe_mul, h_coe, Units.smul_def, smul_eq_mul,
      ← S.ideleM.inv_mul_eq_iff_eq_mul, Subtype.exists, exists_prop, exists_eq_right']
  simp only [h_dvd, S.M_dvd_iff r, Prod.forall, Bool.forall_bool, reduceAboveM_false,
    reduceAboveM_true, RingHom.comp_apply, starRingEnd_apply]

/-- An integral finite adelic isometry `k` reduces to `1` at all chosen places iff `k` is congruent
to `1` modulo the level `M = S.ideleM`, that is, `M⁻¹ (k - 1)` has integral entries. -/
lemma reduction_eq_one_iff (k : S.latticeStabilizer) :
    S.reduction k = 1 ↔ IsIntMatrix (Ô E)
      (S.ideleM⁻¹ • (((k : S.GFin) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) - 1)) := by
  let k' : intGL 𝔰.BesselIndex (Ô E) := ⟨k, k.2⟩
  calc
    -- At a conjugate place the reduction is the inverse adjoint of the one at the place itself.
    _ ↔ ∀ (i : Fin 2) (w : S.chosenPlaces i) (b : Bool),
        S.idOrInvAdjoint b (S.reduction k i w) = 1 := by
      simp only [EmbeddingLike.map_eq_one_iff, forall_const, funext_iff, Pi.one_apply]
    _ ↔ ∀ x : (Σ i : Fin 2, S.chosenPlaces i) × Bool, intGL.map (S.reduceAboveM x) k' = 1 := by
      simp only [Prod.forall, Sigma.forall, ← intGL_map_reduceAboveM, k']
    _ ↔ ∀ (a b : 𝔰.BesselIndex) (x : (Σ i : Fin 2, S.chosenPlaces i) × Bool),
        S.reduceAboveM x (toMatrix k' a b - toMatrix 1 a b) = 0 := by
      simp only [intGL.map_eq_one, forall_comm (α := (Σ i : Fin 2, S.chosenPlaces i) × Bool)]
    _ ↔ _ := forall₂_congr fun a b ↦ by
      rw [← inv_ideleM_smul_mem_iff]
      by_cases hab : a = b <;> simp [k', toMatrix, hab, Units.smul_def]

/-- The image `S.principalLevel` of the kernel of the reduction at the chosen places equals
`unitaryLevel`: the isometries of the Gram matrix `(S.latticeMiddle (𝔸f E)).splitGram` that are
integral over `Ô E` and congruent to `1` modulo the level `M = S.ideleM`. -/
lemma principalLevel_eq_unitaryLevel :
    S.principalLevel = unitaryLevel (Ô E) S.ideleM (S.latticeMiddle (𝔸f E)).splitGram := by
  refine le_antisymm ?_ fun k ⟨hk, h_congr⟩ ↦
    ⟨⟨k, hk⟩, (S.reduction_eq_one_iff ⟨k, hk⟩).2 h_congr, rfl⟩
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k.property, (S.reduction_eq_one_iff k).1 hk⟩

end New.Filling

/-!
## Strong approximation for 𝖴, rational terms of given reduction, and freeness

* `New.Filling.unipotentChar_eq_of_mem_principalLevel`,
  `New.Filling.exists_rat_approx_unipotentChar_eq`: approximation keeps the character
  `S.unipotentChar`.
-/

end
end GRHReadable
end


