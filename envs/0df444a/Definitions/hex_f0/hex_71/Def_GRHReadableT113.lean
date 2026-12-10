-- Prove2me | Definitions.hex_f0.hex_71.Def_GRHReadableT113
-- name    : GRHReadableT113
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:34:39.054639+00:00
-- url     : https://prove2.me/theorems/f071562d-7edd-507b-9707-81c2d07178e7
-- title:
--   Definitions bundle GRHReadableT113 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 74 declarations of that development: 5 definitions, 3 inductive types or structures, 1 instance and 65 theorems. The definitions and types are `GRHReadable.New.Grading.besselMeasure`, `GRHReadable.New.HCParam.kTypeChar`, `GRHReadable.New.Orbital.IsConeSeriesMultiple`, `GRHReadable.New.Orbital.IsOrbitalLaurent`, `GRHReadable.New.Orbital.IsStraightening`, `GRHReadable.New.Orbital.IsWeylFamily`, `GRHReadable.New.Orbital.virtualChar`, `GRHReadable.New.Space.formFin`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.DiscreteSeries.Character.MultiplicityOrbitalIntegral`, `Lib.DiscreteSeries.Character.WeylCharacterFormula`, `Lib.Weil.Periods.BesselIntegral`, `Lib.Weil.Periods.Grading`, `Lib.Weil.Periods.PointLattice`, `New.Spanning.Frames.Gains`, `New.Spanning.Frames.RealBandLimits`, `New.Spanning.Frames.RealShells`, `New.Spanning.Unfolding.Terms`.
--
--   **Imports.** It imports the bundles `GRHReadableT091`, `GRHReadableT092`, `GRHReadableT094`, `GRHReadableT095`, `GRHReadableT096` and `GRHReadableT097` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT131`, `GRHReadableT132`, `GRHReadableT133` and `GRHReadableT134`; the proofs of `GRHReadable.New.Filling.IsNear.levelGauge_le`, `GRHReadable.New.Filling.maxGauge_pos` and `GRHReadable.New.Filling.torsionIndex_pos`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_d2.hex_a0.Def_GRHReadableT091
import Definitions.hex_32.hex_2a.Def_GRHReadableT092
import Definitions.hex_73.hex_3b.Def_GRHReadableT094
import Definitions.hex_7f.hex_1e.Def_GRHReadableT095
import Definitions.hex_4a.hex_92.Def_GRHReadableT096
import Definitions.hex_f1.hex_ac.Def_GRHReadableT097

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.WeylCharacterFormula
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.formalDegree_pos _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
namespace GRHReadable.New.Orbital end GRHReadable.New.Orbital
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Laurent polynomials on the torus and Weyl's character and dimension formulas

Let `ε : n → ℤˣ` be a family of signs and `K = New.maxCompactU ε` the group of unitary matrices in
the unitary group of `New.signMatrix ε`. Its Weyl group consists of the permutations `w` with
`ε ∘ w = ε`. Laurent polynomials are the elements of `ℂ[n → ℤ]`; they are evaluated on the diagonal
torus by `New.Orbital.torusEval`.

## Main definitions and results

* `New.HCParam.rootProd l r`: the product `∏ (x_a - x_b)` over the pairs with `r (ε a) (ε b)` and
  `l b < l a`, where `r` is `Eq` for the compact roots and `Ne` for the noncompact roots.
  `New.Orbital.rootProd_mem_leadingMonomials` finds its top monomial, whose exponent
  `New.HCParam.lowerCount l r a` counts such `b`.
* `New.Orbital.alternant`, `New.Orbital.IsWeylAntisymm`: the alternants `∑ sgn(w) x ^ (μ ∘ w)` over
  the Weyl group, and functions of the exponent that are antisymmetric.
* `New.HCParam.kTypeChar`: the average over conjugation of the matrix coefficient
  `New.weightMinors ν` (a product of principal minors), divided by `New.HCParam.kTypeNormSq ν`.
* `New.Orbital.weyl_character_kTypeChar`, `New.Orbital.weyl_denominator`: Weyl's character and
  denominator formulas for `K`. The first joins
  `New.Orbital.exists_kTypeChar_diagTorusK_eq_torusEval` (the character is a Laurent polynomial) and
  `New.Orbital.torusEval_rootProd_mul_kTypeChar_eq_alternant` (the formula).
* `New.weyl_dimension_formula`: Weyl's dimension formula for `U(n)`.
* `New.Variety.trace_weylRep`: Weyl's character formula at a tuple `g` of invertible matrices with
  distinct eigenvalues, reduced to the diagonal case `New.weyl_character` by conjugation.

Notions from other files:
* `New.HCParam ε`: integer vectors `n → ℤ`, used as weights and as doubled parameters `l = 2λ`.
* `New.HCParam.lowestKType`: the integer vector `Λ = λ + ρ - 2ρ_c` for a parameter `l = 2λ`, the
  highest weight of the lowest `K`-type. With all signs `1` one has `ρ_c = ρ`.
* `New.weylRep κ e`: the representation of `∏_τ GL(n_τ)` sending `g` to `∏_τ det(g_τ) ^ e_τ` times
  the Schur matrix `New.schur κ g`.

## Relation to the literature

Known result: Weyl character formula for U(n) and products of unitary groups. Here the formula for
`K` is deduced from the one for Schur modules at diagonal matrices (`New.weyl_character`): by
Schur's lemma, normalised means over conjugation of products of principal minors are traces of
twisted Schur modules. The dimension formula is obtained by a limit at 1, and the formula for
`∏_τ GL_a(ℂ)` at elements with distinct eigenvalues by diagonalisation. Source: H. Weyl, The
Classical Groups (1939), ch. VII; Fulton and Harris, Representation Theory (1991), Lectures 24-25.

See also `Lib.DiscreteSeries.Character.FormalDegree`.
-/

noncomputable section

namespace New.Orbital

/-!
## Laurent polynomials on the torus, Weyl denominators and alternants

`New.IsKDominant ε (-l) ν` says `ν j ≤ ν i` if `ε i = ε j` and `l j < l i`. `δ` is
`New.HCParam.lowerCount l Eq`, the top exponent of the product over the compact roots.
-/

section LaurentAlternants

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int _root_.AddMonoidAlgebra _root_.UnitAddTorus _root_.AddCircle _root_.Equiv _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.HCParam

variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The value of a Laurent polynomial `P` at `x` is the sum over the exponents `γ` of the
coefficient at `γ` times the monomial `∏ x_a ^ γ_a`. -/
lemma torusEval_eq_sum (x : n → Circle) (P : ℂ[n → ℤ]) :
    torusEval x P = P.coeff.sum fun (γ : n → ℤ) (c : ℂ) ↦ c * ∏ a : n, (x a : ℂ) ^ γ a := by
  simp [torusEval, lift_apply']

variable {ε : n → ℤˣ} (l : HCParam ε) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r]
  {ν : n → ℤ} {P Q : ℂ[n → ℤ]} (w : Perm n)

/-! ### Top monomials, alternants and class functions -/

/-- The value at `x` of `l.rootProd r` is the product of `x a - x b` over the pairs with
`r (ε a) (ε b)` and `l b < l a`. -/
lemma torusEval_rootProd (x : n → Circle) :
    torusEval x (l.rootProd r) =
      ∏ a : n, ∏ b : n with r (ε a) (ε b) ∧ l b < l a, (x a - x b : ℂ) := by
  simp [torusEval, rootProd, Pi.single_apply]

/-- The product `l.rootProd r` of binomials `x_a - x_b` with `l b < l a` does not vanish at a point
of the torus with distinct coordinates. -/
lemma torusEval_rootProd_ne_zero {x : n → Circle} (hx : Injective x) :
    torusEval x (l.rootProd r) ≠ 0 := by
  -- The value is a product of differences `x a - x b` with `l b < l a`, so `a ≠ b`.
  rw [torusEval_rootProd]
  exact prod_ne_zero_iff.2 fun a _ ↦ prod_ne_zero_iff.2 fun b hb ↦
    sub_ne_zero.2 (Circle.coe_injective.ne (hx.ne (by grind)))

/-- At a point `x` of the torus, the alternant of `ν` is the determinant of the matrix with
`(a, b)` entry `x a ^ ν b` if `ε a = ε b` and `0` otherwise. -/
lemma torusEval_alternant (x : n → Circle) :
    torusEval x (alternant ε ν) =
      det (Matrix.of fun a b : n ↦ if ε a = ε b then (x a : ℂ) ^ ν b else 0) := by
  calc torusEval x (alternant ε ν)
    _ = ∑ w : Perm n, if ε ∘ w = ε then (w.sign : ℂ) * ∏ a : n, (x a : ℂ) ^ ν (w a) else 0 := by
      simp [alternant, torusEval, apply_ite (lift ℂ ℂ (n → ℤ) _)]
    _ = ∑ w : Perm n, (w.sign : ℂ) * ∏ a : n, if ε a = ε (w a) then (x a : ℂ) ^ ν (w a) else 0 := by
      simp [prod_ite_zero, funext_iff, eq_comm]
    _ = _ := by simp [← det_transpose (Matrix.of _), det_apply']

section

omit [DecidableEq n]

/-- A Laurent polynomial is determined by its values on the torus. -/
lemma eq_of_torusEval_eq (h_eval : ∀ x : n → Circle, torusEval x P = torusEval x Q) : P = Q := by
  -- On the unit torus the monomials are the characters `mFourier`, which are orthonormal in `L²`,
  -- hence linearly independent.
  have h_indep : LinearIndependent ℂ (mFourier (d := n)) :=
    orthonormal_mFourier.linearIndependent.of_comp _
  have h_value (R : ℂ[n → ℤ]) (t : UnitAddTorus n) :
      Finsupp.linearCombination ℂ mFourier R.coeff t = torusEval (fun a ↦ (t a).toCircle) R := by
    simp [torusEval_eq_sum, Finsupp.sum, Finsupp.linearCombination, mFourier, toCircle_zsmul]
  exact ext (h_indep (ContinuousMap.ext fun t ↦ by rw [h_value, h_value, h_eval]))

/-- Weierstrass approximation on a torus: Laurent polynomials are uniformly dense in the
continuous complex functions on (S¹)ⁿ. -/
lemma denseRange_torusEval :
    DenseRange fun P : ℂ[n → ℤ] ↦ ContinuousMap.mk fun x : n → Circle ↦ torusEval x P := by
  -- Transport the density of the span of the characters `mFourier` on `UnitAddTorus n` along
  -- the homeomorphism with `n → Circle`.
  let φ : UnitAddTorus n ≃ₜ (n → Circle) := .piCongrRight fun _ ↦ homeomorphCircle (by simp)
  let Φ : C(UnitAddTorus n, ℂ) ≃ₜ C(n → Circle, ℂ) := φ.arrowCongr (.refl ℂ)
  -- The characters `mFourier` span a dense subspace.
  refine (Φ.isDenseEmbedding.dense_image.2 fun _ ↦ span_mFourier_closure_eq_top.ge ⟨⟩).mono ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  -- The combination of characters with coefficients `c` becomes the Laurent polynomial `⟨c⟩`.
  refine ⟨⟨c⟩, ContinuousMap.ext fun x ↦ ?_⟩
  obtain ⟨t, rfl⟩ := φ.surjective x
  have h_apply (g : C(UnitAddTorus n, ℂ)) : Φ g (φ t) = g t := by simp [Φ, Homeomorph.arrowCongr]
  rw [h_apply]
  simp [φ, homeomorphCircle_apply, torusEval_eq_sum, Finsupp.sum, mFourier, toCircle_zsmul]

/-- Permuting the coordinates of the point is the same as permuting the exponents of `P`. -/
lemma torusEval_comp_perm (x : n → Circle) :
    torusEval (x ∘ w) P = torusEval x ⟨P.coeff.equivMapDomain (w.arrowCongr 1)⟩ := by
  have h_monomial (γ : n → ℤ) : ∏ a : n, (x (w a) : ℂ) ^ γ a = ∏ a : n, (x a : ℂ) ^ γ (w.symm a) :=
    Fintype.prod_equiv w _ _ (by simp)
  simp [torusEval_eq_sum, h_monomial]

/-- Permuting the variables by `w` multiplies the values of `P` on the torus by `c` exactly when
permuting the exponents by `w` multiplies the coefficients of `P` by `c`. -/
lemma torusEval_comp_eq_mul_iff {c : ℂ} :
    (∀ x : n → Circle, torusEval (x ∘ w) P = c * torusEval x P) ↔
      ∀ ν : n → ℤ, P.coeff (ν ∘ w) = c * P.coeff ν := by
  -- Both sides say that `P` with its exponents permuted by `w` is `c • P`: the left side by
  -- `torusEval_comp_perm` and `eq_of_torusEval_eq`, the right side coefficient by coefficient.
  let P' : ℂ[n → ℤ] := ⟨P.coeff.equivMapDomain (w.arrowCongr 1)⟩
  have h_coeff (ν : n → ℤ) : P'.coeff ν = P.coeff (ν ∘ w) := rfl
  calc (∀ x : n → Circle, torusEval (x ∘ w) P = c * torusEval x P)
    _ ↔ ∀ x : n → Circle, torusEval x P' = torusEval x (c • P) := by simp [torusEval_comp_perm, P']
    _ ↔ P' = c • P := ⟨eq_of_torusEval_eq, fun h _ ↦ by rw [h]⟩
    _ ↔ ∀ ν : n → ℤ, P.coeff (ν ∘ w) = c * P.coeff ν := by
      simp [← coeff_inj, Finsupp.ext_iff, h_coeff]

end

/-- Alternants are antisymmetric under the Weyl group of `K`: the coefficient of `x ^ γ` in
`alternant ε ν` is antisymmetric as a function of `γ`. -/
lemma isWeylAntisymm_alternant : IsWeylAntisymm ε (alternant ε ν).coeff := by
  -- By `torusEval_comp_eq_mul_iff` it is enough to permute `x`. This permutes the rows of the
  -- determinant in `torusEval_alternant`, which multiplies it by `w.sign`.
  intro w hw
  refine (torusEval_comp_eq_mul_iff w).1 fun x ↦ ?_
  rw [torusEval_alternant, torusEval_alternant, ← det_permute]
  congr with a b
  simp [show ε (w a) = ε a from congrFun hw a]

/-- Let `K = maxCompactU ε`, and let `diagTorusK x` be the diagonal matrix with entries `x`. If `f`
on the torus and `d` on `K` satisfy `d (y * diagTorusK x * y⁻¹) = f x` for all `y` and `x`, then `f`
is invariant under every permutation `w` of the coordinates that preserves the signs `ε`. -/
lemma apply_comp_perm_of_conj_invariant {w : Perm n} (x : n → Circle) (hw : ε ∘ w = ε)
    {d : maxCompactU ε → ℂ} {f : (n → Circle) → ℂ}
    (h_inv : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = f x) :
    f (x ∘ w) = f x := by
  -- The permutation matrix `y` of `w` lies in `maxCompactU ε` and conjugates `diagTorusK (x ∘ w)`
  -- to `diagTorusK x`.
  let g : GL n ℂ := permMatrixHom.toHomUnits w
  have hw_apply (a : n) : ε (w a) = ε a := congrFun hw a
  have h_form : (g : Matrix n n ℂ)ᴴ * signMatrix ε * g = signMatrix ε := by
    simp [g, ← Matrix.ext_iff, signMatrix, diagonal, Matrix.mul_apply, sum_ite, hw_apply]
  have h_unitary : (g : Matrix n n ℂ)ᴴ * 1 * g = 1 := by
    simp [g, ← Matrix.ext_iff, Matrix.mul_apply, sum_ite, Matrix.one_apply]
  let y : maxCompactU ε := ⟨⟨g, h_form⟩, h_unitary⟩
  have h_conj : y * diagTorusK (x ∘ w) * y⁻¹ = diagTorusK x := by
    ext
    simp [y, g, diagTorus, ← map_inv, diagonal, Matrix.mul_apply, sum_ite]
  rw [← h_inv y, h_conj, ← h_inv 1, one_mul, inv_one, mul_one]

/-! ### Antisymmetric functions and dominant weights -/

/-- Let `l` be injective and let `δ = l.lowerCount Eq` count, at `a`, the `b` with `ε a = ε b` and
`l b < l a`. For weights `ν` and `ν'` that are monotone in `l` on each class of `ε` (dominant), the
coefficient of the alternant of `ν + δ` at `ν' + δ` is `1` if `ν' = ν` and `0` otherwise. -/
lemma alternant_coeff_of_isKDominant {l : HCParam ε} {ν ν' : n → ℤ} (hl : l.Injective)
    (hν : IsKDominant ε (-l) ν) (hν' : IsKDominant ε (-l) ν') :
    (alternant ε (ν + l.lowerCount Eq)).coeff (ν' + l.lowerCount Eq) = if ν' = ν then 1 else 0 := by
  -- Both `ν + δ` and `ν' + δ` are strictly dominant, so `(ν + δ) ∘ w = ν' + δ` forces `w = 1`.
  set δ : n → ℤ := l.lowerCount Eq
  have h_strict {μ : n → ℤ} {i j : n} (hμ : IsKDominant ε (-l) μ) (hε : ε i = ε j)
      (hji : l j < l i) : (μ + δ) j < (μ + δ) i := by
    -- `δ j < δ i`: the indices below `j` are below `i`, and `j` is below `i` but not below itself.
    exact add_lt_add_of_le_of_lt (hμ i j hε (neg_lt_neg hji)) (ofNat_lt.2 (card_lt_card
      ((ssubset_iff_of_subset (by grind)).2 ⟨j, by simp [hε, hji], by simp⟩)))
  rw [alternant_apply, sum_eq_single 1 (fun w _ h_ne ↦ ite_eq_right ?_) (by simp)]
  · simp [comm]
  rintro ⟨hw, h_eq⟩
  -- Let `i` be the moved index of largest `l`, and `w j = i`; `w i` and `j` are moved too.
  obtain ⟨i, hi, h_max⟩ := w.support.exists_max_image l
    (nonempty_of_ne_empty (mt Perm.support_eq_empty_iff.1 h_ne))
  obtain ⟨j, hj⟩ := w.surjective i
  have hwi_ne : w i ≠ i := Perm.mem_support.1 hi
  have hwi : l (w i) < l i :=
    (h_max (w i) (Perm.apply_mem_support.2 hi)).lt_of_ne (hl.ne hwi_ne)
  have hji : l j < l i := (h_max j (by grind [Perm.mem_support])).lt_of_ne (hl.ne (by grind))
  apply lt_irrefl ((ν' + δ) i)
  calc (ν' + δ) i = (ν + δ) (w i) := (congrFun h_eq i).symm
    _ < (ν + δ) i := h_strict hν (congrFun hw i).symm hwi
    _ = (ν' + δ) j := by rw [← h_eq, Function.comp_apply, hj]
    _ < (ν' + δ) i := h_strict hν' (by simpa [hj] using congrFun hw j) hji

/-- Let `l` be injective. Every exponent `γ` can be sorted by a permutation `w` that preserves the
signs `ε`: the exponent `γ ∘ w` is monotone in `l` on each class of `ε`. -/
lemma exists_perm_comp_eq_and_apply_le_apply {l : HCParam ε} (hl : l.Injective) (γ : n → ℤ) :
    ∃ w : Perm n, ε ∘ w = ε ∧ ∀ a b : n, ε a = ε b → l a ≤ l b → γ (w a) ≤ γ (w b) := by
  -- Order the indices by `l` and let `w` make `γ ∘ w` lexicographically least. An inversion
  -- could be removed by a swap, which makes `γ ∘ w` smaller.
  let : LinearOrder n := LinearOrder.lift' l hl
  obtain ⟨w, hw, h_min⟩ := exists_min_image {w : Perm n | ε ∘ w = ε} (fun w ↦ toLex (γ ∘ w))
    ⟨1, by simp⟩
  simp only [mem_filter_univ] at hw h_min
  refine ⟨w, hw, fun a b hε hab ↦ not_lt.1 fun h_lt ↦ ?_⟩
  have h_swap : ε ∘ ⇑(w * swap a b) = ε := by
    rw [Perm.coe_mul, ← comp_assoc, hw, comp_swap_eq_update]
    simp [hε]
  exact (h_min _ h_swap).not_gt (Pi.lex_desc (f := γ ∘ w) hab h_lt)

omit [DecidableEq n] in
/-- Let `l` be injective and `γ` strictly monotone in `l` on each class of `ε`. Then
`γ - l.lowerCount Eq` is still monotone in `l` on each class (dominant); here `l.lowerCount Eq a`
counts the `b` with `ε a = ε b` and `l b < l a`. -/
lemma isKDominant_sub_lowerCount {l : HCParam ε} (hl : l.Injective) {γ : n → ℤ}
    (h_strict : ∀ a b : n, ε a = ε b → l a < l b → γ a < γ b) :
    IsKDominant ε (-l) (γ - l.lowerCount Eq) := by
  classical
  intro i j hε hji
  -- The indices `b` of the class with `l j ≤ l b < l i` have distinct values `γ b` in
  -- `[γ j, γ i)`, so there are at most `γ i - γ j` of them.
  let below (a : n) : Finset n := {b | ε a = ε b ∧ l b < l a}
  replace hji : l j < l i := by simpa using hji
  have h_maps : Set.MapsTo γ ↑(below i \ below j) ↑(Ico (γ j) (γ i)) := fun _ ↦ by grind
  have h_injOn : Set.InjOn γ ↑(below i \ below j) := fun _ ↦ by grind
  have h_card : #(below i \ below j) ≤ #(Ico (γ j) (γ i)) :=
    card_le_card_of_injOn γ h_maps h_injOn
  have h_sdiff : (#(below i \ below j) : ℤ) = #(below i) - #(below j) := cast_card_sdiff (by grind)
  have h_Ico : (#(Ico (γ j) (γ i)) : ℤ) = γ i - γ j :=
    card_Ico_of_le _ _ (h_strict j i hε.symm hji).le
  change γ j - #(below j) ≤ γ i - #(below i)
  lia

/-- Let `l` be injective and let `l.lowerCount Eq a` count the `b` with `ε a = ε b` and `l b < l a`.
For every exponent `γ` there are an integer `s` and a weight `ν`, monotone in `l` on each class of
`ε` (dominant), such that `t γ = s * t (ν + l.lowerCount Eq)` for every function `t` that is
antisymmetric under the permutations preserving `ε`. -/
lemma exists_sign_isKDominant {l : HCParam ε} (hl : l.Injective) (γ : n → ℤ) :
    ∃ (s : ℤ) (ν : n → ℤ), IsKDominant ε (-l) ν ∧
      ∀ t : (n → ℤ) → ℂ, IsWeylAntisymm ε t → t γ = s * t (ν + l.lowerCount Eq) := by
  by_cases! h_inj : ∃ i j : n, ε i = ε j ∧ γ i = γ j ∧ i ≠ j
  · -- An odd element of the Weyl group fixes `γ`, so `t γ = -t γ`.
    obtain ⟨i, j, hε, hγ, hij⟩ := h_inj
    refine ⟨0, 0, by simp [IsKDominant], fun t ht ↦ ?_⟩
    have h_neg : t γ = -t γ := by
      simpa [show γ ∘ swap i j = γ from funext (apply_swap_eq_self hγ), hij] using
        ht (swap i j) (funext (apply_swap_eq_self hε)) γ
    simpa using self_eq_neg.1 h_neg
  -- Otherwise `γ` is injective on each class of `ε`, and sorting makes it strictly monotone.
  obtain ⟨w, hw, h_mono⟩ := exists_perm_comp_eq_and_apply_le_apply hl γ
  have h_strict (a b : n) (hε : ε a = ε b) (hab : l a < l b) : (γ ∘ w) a < (γ ∘ w) b := by
    refine (h_mono a b hε hab.le).lt_of_ne fun h_eq ↦ hab.ne (congrArg l (w.injective ?_))
    exact h_inj (w a) (w b) ((congrFun hw a).trans (hε.trans (congrFun hw b).symm)) h_eq
  refine ⟨w.sign, γ ∘ w - l.lowerCount Eq, isKDominant_sub_lowerCount hl h_strict, fun t ht ↦ ?_⟩
  rw [sub_add_cancel, ht w hw]
  simp [← mul_assoc, ← cast_mul]

end LaurentAlternants

/-! ## Characters of K-types and Weyl's character formula for K -/

section WeylCharacterK

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.DiscreteSeries _root_.Equiv _root_.GRHReadable.New.HCParam _root_.Matrix.BlockTriangular

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l ν : HCParam (n := n) ε}

/-- The continuous function `g ↦ (∫ y, New.weightMinors ν (y⁻¹ g y)) / ∫ k, |New.weightMinors ν k|²`
on `K`, for Haar measure of mass one. It is defined for every `ν`. If `l` is injective and `ν` is
dominant for the order of `l`, it is the character of highest weight `ν` on the torus (see
`New.Orbital.weyl_character_kTypeChar`). -/
noncomputable def _root_.GRHReadable.New.HCParam.kTypeChar (ν : HCParam ε) : C(maxCompactU ε, ℂ) where
  toFun g := (∫ y : maxCompactU ε, weightMinors ν (y⁻¹ * g * y).1 ∂haarK ε) / ν.kTypeNormSq
  continuous_toFun := by
    -- an integral over the compact group `maxCompactU ε` depends continuously on the parameter `g`
    rw [← (haarK ε).restrict_univ]
    exact (continuous_parametric_integral_of_continuous (by fun_prop (disch :=
      simp [GeneralLinearGroup.det_ne_zero]))
        isCompact_univ).div_const _

/-- Given unitary matrices `g τ` on the blocks `{i | ε i = τ}`, there is an element `y` of `K` whose
matrix is the block diagonal matrix of the `g τ`, reindexed by `n`. Its diagonal blocks are the
`g τ`. -/
lemma exists_maxCompactU_of_blocks
    (g : ∀ τ : ℤˣ, Matrix {i : n // ε i = τ} {i : n // ε i = τ} ℂ)
    (h : ∀ τ : ℤˣ, (g τ)ᴴ * g τ = 1) :
    ∃ y : maxCompactU ε,
      (y : Matrix n n ℂ) = reindex (sigmaFiberEquiv ε) (sigmaFiberEquiv ε) (blockDiagonal' g) ∧
        (y : Matrix n n ℂ).toSquareBlock ε = g := by
  let e : (Σ τ : ℤˣ, {i : n // ε i = τ}) ≃ n := sigmaFiberEquiv ε
  let y : Matrix n n ℂ := reindex e e (blockDiagonal' g)
  have h_block : y ∈ blockDiagAlg ε :=
    mem_blockDiagAlg.2 (by simp +contextual [y, e, sigmaFiberEquiv, blockDiagonal'_apply_ne])
  -- `y` is unitary and commutes with `signMatrix ε`, so it preserves the form
  have h_unitary : yᴴ * y = 1 := by simp [y, ← blockDiagonal'_mul, h, ← Pi.one_def]
  have h_form : yᴴ * signMatrix ε * y = signMatrix ε := by
    rw [Commute.right_comm (h_block _ rfl), h_unitary, one_mul]
  refine ⟨⟨U.of IsHermitianInvolution.isUnit y h_form, mem_maxCompactU.2 h_block⟩, rfl, ?_⟩
  change (y.submatrix e e).blockDiag' = g
  simp [y]

omit [DecidableEq n] in
/-- Let `q τ` enumerate the block `{i | ε i = τ}` by increasing `l`, and let `ν` be dominant:
`ν j ≤ ν i` if `ε i = ε j` and `l j < l i`. Then on each block, read by decreasing `l`, the weight
`ν` is a constant `e τ` plus the partition `New.diagramWeight` of `κ`: its value at `(τ, k)` is the
sum of `κ τ h` for `k < h < N τ`, where `N τ = rankAt _ τ` is the size of the block. -/
lemma exists_eq_const_add_partition (hν : IsKDominant ε (-l) ν)
    (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
    (hq : ∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})),
      l (q τ a) < l (q τ b) ↔ a < b) :
    ∃ (κ : ℤˣ → ℕ → ℕ) (e : ℤˣ → ℤ),
      ∀ (τ : ℤˣ) (k : ℕ) (hk : k < Fintype.card {i : n // ε i = τ}),
        ν (q τ (Fin.rev ⟨k, hk⟩)) =
          e τ + diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ (τ, k) := by
  -- `g τ` lists the values of `ν` on the block, and `κ τ` their successive differences.
  let g (τ : ℤˣ) (k : ℕ) : ℤ := (List.ofFn fun i ↦ ν (q τ i.rev)).getD k 0
  let κ (τ : ℤˣ) (k : ℕ) : ℕ := (g τ (k - 1) - g τ k).toNat
  let μ : ℤˣ × ℕ →₀ ℕ := diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ
  -- `μ (τ, k)` is the sum of the later differences, which telescopes by induction on `k`.
  refine ⟨κ, fun τ ↦ g τ 0 - μ (τ, 0), fun τ k hk ↦ ?_⟩
  have h_value (j : ℕ) (hj : j < Fintype.card {i : n // ε i = τ}) :
      g τ j = ν (q τ (Fin.rev ⟨j, hj⟩)) := by simp [g, hj]
  rw [← h_value k hk]
  induction k with
  | zero => ring
  | succ k ih =>
    have hk' : k < Fintype.card {i : n // ε i = τ} := by omega
    have h_sign : ε (q τ (Fin.rev ⟨k + 1, hk⟩)) = ε (q τ (Fin.rev ⟨k, hk'⟩)) :=
      (q τ _).2.trans (q τ _).2.symm
    have h_lt : l (q τ (Fin.rev ⟨k + 1, hk⟩)) < l (q τ (Fin.rev ⟨k, hk'⟩)) :=
      (hq τ _ _).2 (Fin.rev_lt_rev.2 k.lt_succ_self)
    have h_antitone : g τ (k + 1) ≤ g τ k := by
      simpa [h_value, hk, hk'] using hν _ _ h_sign.symm (neg_lt_neg h_lt)
    have h_succ : μ (τ, k) = μ (τ, k + 1) + κ τ (k + 1) := by
      simp [μ, GL.diagramWeight_eq_succ_add _ τ k, rankAt, hk]
    have h_step : (μ (τ, k) : ℤ) = μ (τ, k + 1) + (g τ k - g τ (k + 1)) := by
      simp [h_succ, κ, h_antitone]
    linarith [ih hk']

/-- On an element `k` of `K`, which is block diagonal for `ε`, the function `New.weightMinors ν`
(the product of determinant powers and principal minors with highest weight `ν`) is the product of
the same functions on the diagonal blocks of `k`. -/
lemma prod_weightMinors_toSquareBlock (k : maxCompactU ε) :
    ∏ τ : ℤˣ, weightMinors (fun i : {i : n // ε i = τ} ↦ ν i)
        ((k : Matrix n n ℂ).toSquareBlock ε τ) = weightMinors ν (k : Matrix n n ℂ) := by
  set A : Matrix n n ℂ := (k : Matrix n n ℂ)
  have h_tri : A.BlockTriangular ε :=
    fun i j hij ↦ mem_blockDiagAlg.1 (mem_maxCompactU.1 k.2) i j hij.ne'
  have h_det : A.det = ∏ τ : ℤˣ, (A.toSquareBlock ε τ).det := h_tri.det_fintype
  have h_ne (τ : ℤˣ) : (A.toSquareBlock ε τ).det ≠ 0 :=
    prod_ne_zero_iff.1 (h_det.symm.trans_ne k.1.1.det_ne_zero) τ (mem_univ τ)
  -- each minor of `A` is the product of the corresponding minors of the blocks
  have h_minor (t : ℤ) : principalMinor A (t ≤ ν ·) =
      ∏ τ : ℤˣ, principalMinor (A.toSquareBlock ε τ) (fun i ↦ t ≤ ν i.1) := by
    have h_minor_tri :
        (1 - diagonal (fun i : n ↦ if t ≤ ν i then (1 : ℂ) else 0) * (1 - A)).BlockTriangular ε :=
      blockTriangular_one.sub ((blockTriangular_diagonal _).mul (blockTriangular_one.sub h_tri))
    simp only [principalMinor_eq_det, h_minor_tri.det_fintype]
    congr! 2 with τ
    ext i j
    simp [toSquareBlock_def, Matrix.one_apply, Subtype.ext_iff]
  let N : ℤ := ∑ j : n, |ν j|
  have h_bounds : ∀ i : n, -N ≤ ν i ∧ ν i ≤ N := neg_sum_abs_le_and_le_sum_abs ν
  calc ∏ τ : ℤˣ, weightMinors (fun i : {i : n // ε i = τ} ↦ ν i) (A.toSquareBlock ε τ)
    _ = (∏ τ : ℤˣ, (A.toSquareBlock ε τ).det) ^ (-N) *
          ∏ t ∈ Ioc (-N) N, ∏ τ : ℤˣ,
            principalMinor (A.toSquareBlock ε τ) (fun i ↦ t ≤ ν i.1) := by
      simp_rw [weightMinors_eq_det_zpow_mul_prod (h_ne _) _ _ (h_bounds ·.1), prod_mul_distrib,
        prod_zpow]
      rw [prod_comm]
    _ = A.det ^ (-N) * ∏ t ∈ Ioc (-N) N, principalMinor A (t ≤ ν ·) := by simp_rw [h_det, h_minor]
    _ = weightMinors ν A :=
      (weightMinors_eq_det_zpow_mul_prod k.1.1.det_ne_zero _ _ h_bounds).symm

/-- Suppose that, with respect to numberings `p τ` of the blocks `{i | ε i = τ}`, the weight `ν` is
a constant `e τ` plus the partition `New.diagramWeight` of `κ` (whose `k`th part is the sum of the
`κ τ h` with `k < h < #block`). Here `New.HCParam.kTypeChar ν` is the function `g ↦ (∫ y,
weightMinors ν (y⁻¹ g y)) / ∫ k, |weightMinors ν k|²` on `K = U(diag ε) ∩ U(n)`, for Haar measure of
mass one; for dominant `ν` it is the character of highest weight `ν`. The claim is that at the
diagonal matrix `diagTorusK x` with entries `x`, `kTypeChar ν` is the trace of `New.schur κ` (the
matrix of the Schur module of `κ`), twisted on each block by the power `e τ` of the determinant. -/
lemma kTypeChar_diagTorusK_eq_trace_schur {κ : ℤˣ → ℕ → ℕ} {e : ℤˣ → ℤ}
    (p : ∀ τ : ℤˣ, {i : n // ε i = τ} ≃ Fin (Fintype.card {i : n // ε i = τ}))
    (hν : ∀ (τ : ℤˣ) (i : {i : n // ε i = τ}),
      ν i = e τ + diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ (τ, p τ i))
    (x : n → Circle) :
    ν.kTypeChar (diagTorusK x) = (∏ τ : ℤˣ, ∏ a : {i : n // ε i = τ}, (x a : ℂ) ^ e τ) *
      (schur κ fun τ : ℤˣ ↦ diagonal fun a : {i : n // ε i = τ} ↦ (x a : ℂ)).trace := by
  -- On `K = ∏ U(m τ)`, `weightMinors ν` is a matrix coefficient of the irreducible representation
  -- `R`, a product of twisted Schur modules. By Schur's lemma `kTypeChar` is the trace of `R`.
  let m (τ : ℤˣ) : Type := {i // ε i = τ}
  -- `blocks k` is the family of the diagonal blocks of `k`
  let toParabolic : maxCompactU ε →* parabolic (R := ℂ) ε :=
    .mk' (fun k ↦ ⟨k.1.1, fun i j hij ↦ mem_blockDiagAlg.1 (mem_maxCompactU.1 k.2) i j hij.ne'⟩)
      fun _ _ ↦ rfl
  let blocks : maxCompactU ε →* ∀ τ, GL (m τ) ℂ :=
    .pi fun τ ↦ (blockHom ε τ).comp toParabolic
  let R : maxCompactU ε →* Matrix (WeylIndexFamily m κ) (WeylIndexFamily m κ) ℂ :=
    (weylRep κ e).comp blocks
  obtain ⟨v, w, h_coeff⟩ : ∃ v w : WeylIndexFamily m κ → ℂ,
      ∀ k : maxCompactU ε, w ⬝ᵥ R k *ᵥ v = weightMinors ν k := by
    let u : WeylIndexFamily m κ → ℂ := weylEval m κ (permArray fun τ i ↦ (p τ i : ℕ))
    refine ⟨u, u ᵥ* weylGramOver, fun k ↦ ?_⟩
    rw [← dotProduct_mulVec, ← prod_weightMinors_toSquareBlock k]
    refine (weylRep_coeff_eq_prod_weightMinors p (blocks k)).trans (prod_congr rfl fun τ _ ↦ ?_)
    exact congrArg₂ weightMinors (funext fun i ↦ (hν τ i).symm) rfl
  have h_cont : Continuous fun k : maxCompactU ε ↦ R k := by
    simp [R, blocks, toParabolic, weylRep, Units.smul_def, blockHom, toSquareBlock_def]
    -- `try` is needed as the discharger is run on other side conditions as well
    fun_prop (disch := try exact fun k ↦ .inl (blocks k _).det_ne_zero)
  -- The mean `A` of `R g (v wᵀ) R g⁻¹` over `K` commutes with `R`, hence is a scalar `z`;
  -- `h_mean L` says that `L A` is the mean of `L (R g (v wᵀ) R g⁻¹)` for a linear map `L`.
  obtain ⟨A, hA, h_mean⟩ :=
    exists_intertwining_mean (haarK ε) R R (vecMulVec v w) (by fun_prop)
  obtain ⟨z, rfl⟩ : A ∈ Set.range (scalar (WeylIndexFamily m κ)) :=
    mem_range_scalar_of_commute_schur fun g hg ↦ by
      obtain ⟨y, -, rfl⟩ := exists_maxCompactU_of_blocks g hg
      -- the two sides differ from those of `A * R y = R y * A` by a nonzero scalar
      simpa [R, weylRep, Units.smul_def, GeneralLinearGroup.det_ne_zero, zpow_ne_zero] using! hA y
  have h_one : w ⬝ᵥ v = 1 := by simpa using h_coeff 1
  -- Apply the functionals `X ↦ tr (X R k)` and `X ↦ wᵀ X v` to the mean; the second takes the
  -- value `z` on the scalar, because `wᵀ v = weightMinors ν 1 = 1`.
  have h_integral (k : maxCompactU ε) :
      ∫ g, weightMinors ν (g⁻¹ * k * g).1 ∂haarK ε = z * (R k).trace := by
    have h_trace_conj (g : maxCompactU ε) :
        (R g * vecMulVec v w * R g⁻¹ * R k).trace = weightMinors ν (g⁻¹ * k * g).1 := by
      rw [← h_coeff]
      simp [mul_vecMulVec, vecMulVec_mul, ← dotProduct_mulVec, dotProduct_comm (_ *ᵥ _)]
    simpa [h_trace_conj, ← smul_one_eq_diagonal] using
      h_mean (traceLinearMap _ ℂ ℂ ∘ₗ .mulRight ℂ (R k))
  have h_norm : ν.kTypeNormSq = z := by
    -- the functional `X ↦ wᵀ X v`
    let coeffMap : Matrix (WeylIndexFamily m κ) (WeylIndexFamily m κ) ℂ →ₗ[ℂ] ℂ :=
      (dotProductBilin ℂ ℂ w).comp ((mulVecBilin ℂ ℂ).flip v)
    have h_normSq (g : maxCompactU ε) :
        coeffMap (R g * vecMulVec v w * R g⁻¹) = (‖weightMinors ν g‖ ^ 2 : ℝ) := by
      simp [coeffMap, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, ← dotProduct_mulVec,
        weightMinors_unitary_inv, conj_mul', h_coeff]
    rw [kTypeNormSq, ← integral_complex_ofReal,
      ← show coeffMap (scalar _ z) = z by simp [coeffMap, ← smul_one_eq_diagonal, h_one],
      ← h_mean coeffMap]
    simp [h_normSq]
  have h_trace (k : maxCompactU ε) : ν.kTypeChar k = (R k).trace := by
    simp [↓h_integral, ← h_norm, ne_of_gt, kTypeChar]
  have h_blocks (τ : ℤˣ) :
      (blocks (diagTorusK x) τ : Matrix (m τ) (m τ) ℂ) = diagonal fun a : m τ ↦ (x a : ℂ) := by
    ext
    simp [m, blocks, toParabolic, blockHom, toSquareBlock_def, diagTorus, diagonal_apply,
      Subtype.val_inj]
  rw [h_trace]
  simp [R, weylRep, Units.smul_def, GeneralLinearGroup.val_det_apply, h_blocks, m, prod_zpow]

omit [DecidableEq n] in
/-- If `q τ` enumerates the block of sign `τ` by increasing `l`, then the indices of this block at
which `l` is below `l (q τ j)` are the `q τ i` with `i < j`. -/
lemma filter_lt_eq_map_Iio
    (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
    (hq : ∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})),
      l (q τ a) < l (q τ b) ↔ a < b)
    (τ : ℤˣ) (j : Fin (Fintype.card {i : n // ε i = τ})) :
    ({b : n | τ = ε b ∧ l b < l (q τ j)} : Finset n) = (Iio j).map (q τ).asEmbedding := by
  ext b
  simp only [mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨rfl, h_lt⟩
    exact ⟨(q (ε b)).symm ⟨b, rfl⟩, by simpa [← hq] using h_lt, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(q τ i).2.symm, (hq τ i j).2 (mem_Iio.1 hi)⟩

/-- If `q τ` enumerates the block of sign `τ` by increasing `l`, then on the torus the product over
the compact roots is the product over the blocks of Vandermonde determinants. -/
lemma torusEval_rootProd_eq_prod_vandermonde
    (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
    (hq : ∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})),
      l (q τ a) < l (q τ b) ↔ a < b)
    (x : n → Circle) :
    torusEval x (l.rootProd Eq) =
      ∏ τ : ℤˣ, (vandermonde ((fun a : {i : n // ε i = τ} ↦ (x a : ℂ)) ∘ q τ)).det := by
  rw [torusEval_rootProd, ← Fintype.prod_fiberwise ε]
  congr with τ
  calc ∏ a : {i : n // ε i = τ}, ∏ b : n with ε a = ε b ∧ l b < l a, (x a - x b : ℂ)
    _ = ∏ j : Fin (Fintype.card {i : n // ε i = τ}), ∏ i ∈ Iio j,
          (x (q τ j) - x (q τ i) : ℂ) := by
      rw [← (q τ).prod_comp]
      simp [(q τ _).2, filter_lt_eq_map_Iio q hq]
    _ = ∏ i : Fin (Fintype.card {i : n // ε i = τ}), ∏ j ∈ Ioi i,
          (x (q τ j) - x (q τ i) : ℂ) := prod_comm' (by simp)
    _ = _ := (det_vandermonde _).symm

/-- Let `l` be injective and `ν` dominant for the order of `l`. Enumerate each block `{i | ε i = τ}`
by increasing `l`, through `q τ`. Then on the block, read by decreasing `l`, the weight `ν` is a
constant `e τ` plus the partition `New.diagramWeight` of some `κ` (value at `(τ, k)`: the sum of
`κ τ h` for `k < h < rankAt _ τ`, the block size), and on the torus `New.HCParam.kTypeChar ν` is the
trace of `New.schur κ` twisted by the powers `e τ` of the determinants of the blocks. -/
lemma exists_kTypeChar_diagTorusK_eq_trace_schur (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
    ∃ (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
      (κ : ℤˣ → ℕ → ℕ) (e : ℤˣ → ℤ),
      (∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})), l (q τ a) < l (q τ b) ↔ a < b) ∧
      (∀ (τ : ℤˣ) (j : Fin (Fintype.card {i : n // ε i = τ})),
        ν (q τ j) = e τ + diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ (τ, j.rev)) ∧
      ∀ x : n → Circle, ν.kTypeChar (diagTorusK x) =
        (∏ τ : ℤˣ, ∏ a : {i : n // ε i = τ}, (x a : ℂ) ^ e τ) *
          (schur κ fun τ : ℤˣ ↦ diagonal fun a : {i : n // ε i = τ} ↦ (x a : ℂ)).trace := by
  let m (τ : ℤˣ) : Type := {i // ε i = τ}
  have h_enum (τ : ℤˣ) : ∃ q : Fin (Fintype.card (m τ)) ≃ m τ,
      ∀ a b : Fin (Fintype.card (m τ)), l (q a).1 < l (q b).1 ↔ a < b :=
    exists_equiv_fin_lt_iff (n := m τ) hl.injOn.injective
  choose q hq using h_enum
  obtain ⟨κ, e, h_partition⟩ := exists_eq_const_add_partition hν q hq
  have hν_q (τ : ℤˣ) (j : Fin (Fintype.card (m τ))) :
      ν (q τ j).1 = e τ + diagramWeight (rankAt m) κ (τ, j.rev) := by
    simpa only [Fin.eta, Fin.rev_rev] using h_partition τ j.rev j.rev.2
  -- `(q τ).symm.trans Fin.revPerm` numbers the block by decreasing `l`.
  exact ⟨q, κ, e, hq, hν_q, kTypeChar_diagTorusK_eq_trace_schur
    (fun τ ↦ (q τ).symm.trans Fin.revPerm) fun τ i ↦ by simpa using hν_q τ ((q τ).symm i)⟩

/-- If `l` is injective and `ν` is dominant for the order of `l`, then on the diagonal torus
`New.HCParam.kTypeChar ν` is given by a Laurent polynomial. -/
lemma exists_kTypeChar_diagTorusK_eq_torusEval (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
    ∃ P : AddMonoidAlgebra ℂ (n → ℤ), ∀ x : n → Circle,
      ν.kTypeChar (diagTorusK x) = torusEval x P := by
  -- The character is a twisted trace of `schur κ`, which on diagonal matrices is diagonal with
  -- monomial entries.
  obtain ⟨-, κ, e, -, -, h_char⟩ := exists_kTypeChar_diagTorusK_eq_trace_schur hl hν
  let m (τ : ℤˣ) : Type := {i // ε i = τ}
  let P : AddMonoidAlgebra ℂ (n → ℤ) :=
    ∑ i : WeylIndexFamily m κ, ∏ τ, ∏ a : m τ, .single (Pi.single a.1 (e τ + tableauWeight i τ a)) 1
  refine ⟨P, fun x ↦ ?_⟩
  have h_single (a : n) (c : ℤ) : torusEval x (.single (Pi.single a c) 1) = (x a : ℂ) ^ c := by
    simp [torusEval, Pi.single_apply]
  have h_value : torusEval x P =
      ∑ i : WeylIndexFamily m κ, ∏ τ, ∏ a : m τ, (x a.1 : ℂ) ^ (e τ + tableauWeight i τ a) := by
    simp only [P, map_sum, map_prod, h_single]
  rw [h_char, h_value, schur_diagonal, trace_diagonal, mul_sum]
  simp only [zpow_add₀ (Circle.coe_ne_zero _), zpow_natCast, prod_mul_distrib, m]

/-- Weyl's character formula for `K` at a point `x` of the torus. Let `l` be injective and `ν`
dominant for the order of `l`. The product of `x a - x b` over `ε a = ε b`, `l b < l a`, times
`New.HCParam.kTypeChar ν` at the diagonal matrix with entries `x`, is
`∑ sgn(w) x ^ ((ν + δ) ∘ w)`, where `δ a` is the number of such `b` and `w` runs over the
permutations preserving `ε`. -/
lemma torusEval_rootProd_mul_kTypeChar_eq_alternant (hl : l.Injective)
    (hν : IsKDominant ε (-l) ν) (x : n → Circle) :
    torusEval x (l.rootProd Eq) * ν.kTypeChar (diagTorusK x) =
      torusEval x (alternant ε (ν + l.lowerCount Eq)) := by
  -- The character is a twisted trace of Schur modules, and `weyl_character` (the formula for
  -- Schur modules of `GL`) applies to each block.
  set δ : n → ℤ := l.lowerCount Eq
  obtain ⟨q, κ, e, hq, hν_q, h_char⟩ := exists_kTypeChar_diagTorusK_eq_trace_schur hl hν
  -- The alternant over the Weyl group of `K` is the determinant of a block diagonal matrix `Z`,
  -- and the denominator is a product of Vandermonde determinants.
  let Z : Matrix n n ℂ := of fun a b ↦ if ε a = ε b then (x a : ℂ) ^ (ν + δ) b else 0
  have h_tri : Z.BlockTriangular ε := fun a b hab ↦ ite_eq_right hab.ne'
  have h_alt : torusEval x (alternant ε (ν + δ)) = ∏ τ : ℤˣ, (Z.toSquareBlock ε τ).det :=
    (torusEval_alternant x).trans h_tri.det_fintype
  rw [torusEval_rootProd_eq_prod_vandermonde q hq, h_char, mul_rotate', weyl_character q,
    ← prod_mul_distrib, h_alt]
  -- In each block, move the factor `∏ a, x a ^ e τ` into the determinant and compare entries.
  congr with τ
  rw [← det_submatrix_equiv_self (q τ), ← (q τ).prod_comp, ← det_mul_column]
  have hδ_q (j : Fin (Fintype.card {i : n // ε i = τ})) : δ (q τ j) = (j : ℤ) := by
    simp [δ, lowerCount, (q τ j).2, filter_lt_eq_map_Iio q hq]
  congr with i j
  simp [toSquareBlock_def, Z, (q τ _).2, hν_q, hδ_q, zpow_add₀, pow_add, mul_assoc]

/-- Weyl's character formula for `K`. Let `l` be injective and `ν` dominant for `K` in the order of
`l`: `ν b ≤ ν a` if `ε a = ε b` and `l b < l a` (this is `New.IsKDominant ε (-l) ν`). Let `χ x` be
`New.HCParam.kTypeChar ν` at the diagonal matrix with entries `x`. (a) `χ` is given by a Laurent
polynomial in `x`; (b) `∏ (x a - x b) * χ x = ∑ sgn(w) x ^ ((ν + δ) ∘ w)`, the product over
`ε a = ε b`, `l b < l a`, with `δ a` the number of such `b`, the sum over the permutations
preserving `ε`. -/
lemma weyl_character_kTypeChar (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
    (∃ P : AddMonoidAlgebra ℂ (n → ℤ), ∀ x : n → Circle,
      ν.kTypeChar (diagTorusK x) = torusEval x P) ∧
    ∀ x : n → Circle,
      torusEval x (l.rootProd Eq) * ν.kTypeChar (diagTorusK x) =
        torusEval x (alternant ε (ν + l.lowerCount Eq)) :=
  ⟨exists_kTypeChar_diagTorusK_eq_torusEval hl hν,
    torusEval_rootProd_mul_kTypeChar_eq_alternant hl hν⟩

/-- Weyl's denominator formula for `K`: for injective `l`, the product of `x a - x b` over
`ε a = ε b`, `l b < l a` is `∑ sgn(w) x ^ (δ ∘ w)` over the permutations `w` that preserve
`ε`, where `δ a` is the number of such `b`. -/
lemma weyl_denominator (hl : l.Injective) : l.rootProd Eq = alternant ε (l.lowerCount Eq) := by
  -- the case `ν = 0` of the character formula, where the character is `1`
  refine eq_of_torusEval_eq fun x ↦ ?_
  have h_char : kTypeChar (0 : HCParam ε) (diagTorusK x) = 1 := by
    simp [kTypeNormSq, kTypeChar, GeneralLinearGroup.det_ne_zero, Pi.zero_def]
  simpa [h_char] using
    torusEval_rootProd_mul_kTypeChar_eq_alternant (ν := 0) hl (by simp [IsKDominant]) x

/-- Every element of the compact group `K` is conjugate in `K` to an element of the diagonal
torus. -/
lemma exists_conj_diagTorusK (k : maxCompactU ε) :
    ∃ (y : maxCompactU ε) (x : n → Circle), y * diagTorusK x * y⁻¹ = k := by
  -- Write `k = exp X` with `X` block diagonal, and diagonalise the Hermitian blocks of `-I • X`
  -- by unitary matrices; these assemble to the conjugating element `y`.
  obtain ⟨X, hXk, hX⟩ := exists_expU_eq_maxCompactU k
  set H : Matrix n n ℂ := -Complex.I • X.1 with hH
  have h_herm (t : ℤˣ) : (H.toSquareBlock ε t).IsHermitian := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simpa [hH, hi, hj, signMatrix, add_eq_zero_iff_eq_neg, field, toSquareBlock_def] using
      congrFun (congrFun (X.2 : X.1ᴴ * signMatrix ε + signMatrix ε * X.1 = 0) i) j
  let U (t : ℤˣ) : Matrix {i // ε i = t} {i // ε i = t} ℂ := (h_herm t).eigenvectorUnitary.1
  obtain ⟨y, hy, -⟩ := exists_maxCompactU_of_blocks U
    fun t ↦ Unitary.coe_star_mul_self (h_herm t).eigenvectorUnitary
  -- `θ i` is the eigenvalue with index `i` of the block that contains `i`
  let θ (i : n) : ℝ := (h_herm (ε i)).eigenvalues ⟨i, rfl⟩
  let e : Matrix (Σ t : ℤˣ, {i // ε i = t}) (Σ t : ℤˣ, {i // ε i = t}) ℂ ≃+* Matrix n n ℂ :=
    reindexRingEquiv ℂ (sigmaFiberEquiv ε)
  have h_spectral : H.toSquareBlock ε =
      fun t ↦ U t * diagonal (fun i ↦ ((h_herm t).eigenvalues i : ℂ)) * star (U t) :=
    funext fun t ↦ (h_herm t).spectral_theorem
  -- `H` is block diagonal, as `X` is, so it is recovered from its blocks
  have h_recover : e (blockDiagonal' (H.toSquareBlock ε)) = H := by
    refine e.eq_symm_apply.1 (ext fun ⟨s, i, hi⟩ ⟨t, j, hj⟩ ↦ ?_)
    by_cases hst : s = t
    · subst hst
      simp [e, sigmaFiberEquiv, toSquareBlock_def]
    · have h_off : X.1 i j = 0 := mem_blockDiagAlg.1 hX i j (by rwa [hi, hj])
      simp [e, hH, sigmaFiberEquiv, blockDiagonal'_apply_ne, hst, h_off]
  have h_eigenvalues : e (blockDiagonal' fun t ↦ diagonal fun i ↦ ((h_herm t).eigenvalues i : ℂ)) =
      diagonal fun i ↦ (θ i : ℂ) := by
    simp [e, θ, submatrix_diagonal_equiv, blockDiagonal'_diagonal]
    -- on both sides the index of `i` within its block is `⟨i, rfl⟩`
    exact fun i ↦ rfl
  have hy_eq : e (blockDiagonal' U) = (y : Matrix n n ℂ) := hy.symm
  have hy_star : e (blockDiagonal' fun t ↦ star (U t)) = (y : Matrix n n ℂ)⁻¹ := by
    simp [e, hy, ↓maxCompactU.coe_inv, star_eq_conjTranspose]
  have h_conj : H =
      (y : Matrix n n ℂ) * diagonal (fun i ↦ (θ i : ℂ)) * (y : Matrix n n ℂ)⁻¹ := by
    rw [← h_recover, h_spectral, blockDiagonal'_mul, blockDiagonal'_mul, map_mul, map_mul, hy_eq,
      h_eigenvalues, hy_star]
  have h_diag : (X : Matrix n n ℂ) =
      (y : Matrix n n ℂ) * diagonal (fun i ↦ θ i * Complex.I) * (y : Matrix n n ℂ)⁻¹ := by
    rw [show (X : Matrix n n ℂ) = Complex.I • H by simp [hH, smul_smul], h_conj, ← smul_mul_assoc,
      ← mul_smul_comm, ← diagonal_smul]
    simp [Pi.smul_def, mul_comm Complex.I]
  -- exponentiate: `exp` commutes with conjugation and acts entrywise on a diagonal matrix
  refine ⟨y, fun i ↦ Circle.exp (θ i), (Subtype.ext (Subtype.ext (Units.ext ?_))).symm⟩
  simp [← hXk, h_diag, exp_eq_exp_ℂ, ← Pi.exp_def, ← exp_diagonal, ← Matrix.exp_conj, diagTorus]

end WeylCharacterK

end New.Orbital

/-!
## Weyl's dimension formula for U(n)

`New.weyl_dimension_formula` evaluates `Λ.kTypeNormSq = ∫ |New.weightMinors Λ k|² dk` over `U(n)`
(all signs `1`). In the classical theory this is the reciprocal of the dimension of the
representation of highest weight `Λ = λ - ρ`, where `ρ` is half the sum of the positive roots.
-/

section WeylDimension

open _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New _root_.GRHReadable.New.Orbital _root_.AddCircle _root_.GRHReadable.New.HCParam _root_.GRHReadable.Matrix _root_.Matrix
/-- For an injective `l` with all signs `1`, the numbers `δ i = l.lowerCount Eq i` of the `j` with
`l j < l i` run through `0, …, n - 1`, so their Vandermonde product, taken in the order of `l`, is
`∏_{i < n} i !`. -/
lemma New.HCParam.prod_prod_lowerCount_sub {n : Type} [Fintype n] [DecidableEq n]
    {l : HCParam (1 : n → ℤˣ)} (hl : l.Injective) :
    ∏ i : n, ∏ j : n with l j < l i, ((l.lowerCount Eq i : ℂ) - l.lowerCount Eq j) =
      ∏ i ∈ range (Fintype.card n), (i ! : ℂ) := by
  obtain ⟨e, he⟩ := exists_equiv_fin_lt_iff hl
  have h_map (a : Fin (Fintype.card n)) :
      ({b | l b < l (e a)} : Finset n) = (Iio a).map e.toEmbedding := by
    ext b
    obtain ⟨c, rfl⟩ := e.surjective b
    simp [he]
  have h_count (a : Fin (Fintype.card n)) : l.lowerCount Eq (e a) = (a : ℤ) := by
    simp [lowerCount, h_map]
  have h_factorial (a : ℕ) : ∏ k ∈ range a, ((a : ℂ) - k) = a ! := by
    rw [prod_range_natCast_sub, ← descFactorial_eq_prod_range, descFactorial_self]
  calc _ = ∏ a : Fin (Fintype.card n), ∏ k ∈ range (a : ℕ), ((a : ℂ) - k) := by
        simp [← e.prod_comp, h_map, h_count, ← Iio_eq_range, ← Fin.map_valEmbedding_Iio]
    _ = _ := by simp only [h_factorial, Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ (i ! : ℂ))]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- Weyl's dimension formula for `U(n)`. Let `l = 2λ` be a parameter for all signs `1` (distinct
entries congruent to `n - 1` mod 2; the gap `h` plays no role as all signs are equal) and
`Λ = l.lowestKType = λ - ρ`. The number `Λ.kTypeNormSq` is the integral of `|New.weightMinors Λ k|²`
over `U(n)` for Haar measure of mass one, and `New.weylDimensionPoly l` is the product of `λᵢ - λⱼ`
over `λⱼ < λᵢ`, divided by `∏_{i < n} i !`. The statement says that the inverse of the former is
the latter. By Schur orthogonality the inverse of the former is the dimension of the representation
of highest weight `Λ` (compare `New.IsHCParam.prod_formalDegree`). -/
lemma New.weyl_dimension_formula {n : Type} [Fintype n] [DecidableEq n] {l : HCParam (1 : n → ℤˣ)}
    {h : ℕ} (h_gap : l.HasGap h) :
    l.lowestKType.kTypeNormSq⁻¹ = weylDimensionPoly l := by
  -- Compare the denominator formula and the character formula for `Λ` along two one-parameter
  -- subgroups of the torus, divide by a power of `t` and let `t → 0`.
  -- `δ i` counts the `j` with `l j < l i`; `x a t` has entries `exp (I t aᵢ)`; `χ ν` is the
  -- character on the torus; `Δ` is the Vandermonde product in the order of `l`.
  set Λ : HCParam (1 : n → ℤˣ) := l.lowestKType
  let δ : n → ℤ := l.lowerCount Eq
  let x (a : n → ℤ) (t : ℝ) (i : n) : Circle := Circle.exp t ^ a i
  let χ (ν : HCParam (1 : n → ℤˣ)) (y : n → Circle) : ℂ := ν.kTypeChar (diagTorusK y)
  let Δ (a : n → ℂ) : ℂ := ∏ i, ∏ j with l j < l i, (a i - a j)
  have hΔ (y : n → Circle) : Orbital.torusEval y (l.rootProd Eq) = Δ (y ·) := by
    simp [torusEval_rootProd, Δ]
  -- Both sides are the determinant of `exp (I t (Λ + δ)ᵢ δⱼ)`, one of them transposed: the left by
  -- the denominator formula, the right by the character formula.
  have h_swap (t : ℝ) : Δ (x (Λ + δ) t ·) = Δ (x δ t ·) * χ Λ (x δ t) := by
    rw [← hΔ, ← hΔ,
      torusEval_rootProd_mul_kTypeChar_eq_alternant h_gap.injective h_gap.isKDominant_lowestKType,
      weyl_denominator h_gap.injective, torusEval_alternant, torusEval_alternant, ← det_transpose]
    simp [x, δ, Λ, transpose, zpow_comm]
  -- Each factor `exp (I t aᵢ) - exp (I t aⱼ)`, divided by `t`, tends to `I (aᵢ - aⱼ)`.
  have h_lim (a : n → ℤ) : Filter.Tendsto (fun t : ℝ ↦ (∏ i, (t : ℂ) ^ #{j | l j < l i})⁻¹ *
      Δ (x a t ·)) (nhdsWithin 0 {0}ᶜ) (nhds ((∏ i, Complex.I ^ #{j | l j < l i}) * Δ (a ·))) := by
    have h_exp (c : ℂ) : HasDerivAt (fun t : ℝ ↦ cexp (c * (t * Complex.I))) (c * Complex.I) 0 := by
      simpa using (((hasDerivAt_id 0).ofReal_comp.mul_const Complex.I).const_mul c).cexp
    have h_slope (i j : n) : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (x a t i - x a t j))
        (nhdsWithin 0 {0}ᶜ) (nhds (Complex.I * (a i - a j))) := by
      simpa [exp_int_mul, mul_comm _ Complex.I, ← mul_sub, x] using
        ((h_exp (a i)).sub (h_exp (a j))).tendsto_slope_zero
    simpa [Δ, prod_mul_distrib] using
      tendsto_finsetProd univ fun i _ ↦ tendsto_finsetProd {j | l j < l i} fun j _ ↦ h_slope i j
  -- The limits of the two sides of `h_swap` agree, and at the identity `χ Λ 1 = Λ.kTypeNormSq⁻¹`.
  have h_cont : Continuous fun t ↦ χ Λ (x δ t) := by fun_prop
  have h_scaled : Filter.Tendsto
      (fun t : ℝ ↦ (∏ i, (t : ℂ) ^ #{j | l j < l i})⁻¹ * Δ (x δ t ·) * χ Λ (x δ t))
      (nhdsWithin 0 {0}ᶜ) (nhds ((∏ i, Complex.I ^ #{j | l j < l i}) * Δ ((Λ + δ) ·))) :=
    (h_lim (Λ + δ)).congr fun t ↦ by rw [h_swap, mul_assoc]
  have h_limit_eq : Δ (δ ·) * (Λ.kTypeNormSq : ℂ)⁻¹ = Δ ((Λ + δ) ·) := by
    have h_id : χ Λ (x δ 0) = (Λ.kTypeNormSq : ℂ)⁻¹ := by
      simp [χ, kTypeChar, x, diagTorusK, diagTorus]
    -- cancel the powers of `I`
    simpa [h_id, prod_eq_zero_iff, mul_assoc] using
      tendsto_nhds_unique ((h_lim δ).mul h_cont.continuousWithinAt) h_scaled
  -- `Λ + δ` differs from `l / 2` by the constant `(n - 1) / 2`.
  have h_shift (i : n) : (2 * (Λ + δ) i + 1 : ℂ) = l i + Fintype.card n := by
    have h_two : 2 * Λ i = l i - (#{j | l j < l i} - #{j | l i < l j}) := by
      simpa [twoRho] using two_mul_lowestKType h_gap i
    norm_cast
    rw [Pi.add_apply, show δ i = #{j | l j < l i} by simp [δ, lowerCount],
      ← card_lt_add_card_gt_add_one h_gap.injective i]
    omega
  -- `δ` is a permutation of `0, …, n - 1`, so its Vandermonde product is `∏ i !`.
  rw [weylDimensionPoly, eq_div_iff (by positivity), ← ofReal_inj, mul_comm]
  push_cast [← HCParam.prod_prod_lowerCount_sub h_gap.injective]
  refine h_limit_eq.trans (prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_)
  linear_combination (h_shift i - h_shift j) / 2

end WeylDimension

/-!
## Weyl's character formula at regular elements via Vandermonde determinants

* `New.Variety.det_zpow_add`: a common integer shift of the exponents comes out of a generalised
  Vandermonde determinant in nonzero numbers.
* `New.Variety.trace_weylRep`: the character formula at elements with distinct eigenvalues.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.MultiplicityOrbitalIntegral
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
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
# K-type multiplicities of the discrete series and orbital integrals as Laurent polynomials

Let `G = New.USign ε` be the unitary group of `diag ε`, and let `K = New.maxCompactU ε` be its
subgroup of unitary matrices. Let `ψ = New.HCParam.dsCoeff l` be the discrete series coefficient
with parameter `l = 2λ`. On the torus `New.diagTorus ε`, consider the normalised orbital integral
Θ(x) = `New.HCParam.formalDegree l` ∫_G ψ(g⁻¹ x g) dg. Θ times suitable products of differences
`x_a - x_b` is a Laurent polynomial, and the integrality of the multiplicities is the key input for
this.

## Main definitions and results

* `New.Orbital.exists_kType_multiplicity`: for a dominant weight ν and a large gap,
  `formalDegree * ∫_G ∫_K conj (kTypeChar ν k) ψ(g⁻¹ k g)` is a natural number, `1` for ν equal to
  the lowest `K`-type `New.HCParam.lowestKType l` and `0` for ν off
  `lowestKType l + New.HCParam.rootCone l`.
* `New.Orbital.integrable_mul_dsCoeff_conj`: for the gap 500 n³ + 10 n⁵, the orbital integrals times
  a power of the product over the noncompact roots converge absolutely, uniformly on `K`.
* `New.Orbital.IsConeSeriesMultiple`: `P` is `D` times a formal series with coefficient `1` at
  `x^a` whose exponents lie in alternants of weights in `a` plus the root cone.
* `New.Orbital.exists_laurent_orbital_integral`: the orbital integral times the denominators is a
  Laurent polynomial that is such a multiple.

Notions from other files:
* `New.weightMinors`: the coefficient m_ν of a highest vector of weight ν, a product of principal
  minors and a power of the determinant.
* `New.HCParam.HasLargeGap`: l = 2λ is a parameter with |λ_i - λ_j| ≥ 500 n³ + A whenever
  ε_i ≠ ε_j.
* `New.IsKDominant ε (-l) ν`, below "`K`-dominant in the order of `-l`": `ν j ≤ ν i` whenever
  `ε i = ε j` and `l j < l i`, so ν is dominant for the compact roots that are positive for l.
* `New.HCParam.lowestKType`: Λ = λ + ρ - 2ρ_c, the highest weight of the lowest K-type.
* `New.HCParam.formalDegree`: for signs ε and l = 2λ, the reciprocal of the integral of |c_λ|² over
  U(diag ε) for the compact dual measure.

## Relation to the literature

See `Lib.DiscreteSeries.Character.FormalDegree`.
-/

/-!
## Multiplicities of K-types computed via characters

`K` carries the Haar probability measure `New.haarK ε`. `New.HCParam.kTypeChar ν` is the mean over
conjugation by `K` of `New.weightMinors ν`, divided by `New.HCParam.kTypeNormSq ν`.
-/

namespace New.Orbital

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.GRHReadable.New.DiscreteSeries _root_.InnerProductSpace _root_.GRHReadable.New.GlModule _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.HCParam

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {A : ℕ} {l ν : HCParam (n := n) ε}

/-- For continuous `f`, the integral over `K` of `f` against `conj (kTypeChar ν)` is the mean over
`y ∈ K` of the integrals of `k ↦ f (y k y⁻¹)` against `conj (weightMinors ν)`, divided by
`kTypeNormSq ν`. -/
lemma integral_mul_conj_kTypeChar {f : maxCompactU ε → ℂ} (hf : Continuous f := by fun_prop) :
    ∫ k : maxCompactU ε, f k * conj (ν.kTypeChar k) ∂haarK ε =
      ∫ y : maxCompactU ε, (∫ k : maxCompactU ε,
        conj (weightMinors ν k.val) * f (y * k * y⁻¹) ∂haarK ε) / ν.kTypeNormSq ∂haarK ε := by
  -- Fubini, after the substitution `k ↦ y⁻¹ * k * y` in the inner integral.
  let F (y k : maxCompactU ε) : ℂ := f (y * k * y⁻¹) * conj (weightMinors ν k)
  have h_skew : ∫ k, ∫ y, F y (y⁻¹ * k * y) ∂haarK ε ∂haarK ε =
      ∫ y, ∫ k, F y k ∂haarK ε ∂haarK ε :=
    (integral_skew_product (f := F.uncurry)
      (fun y ↦ ((measurePreserving_mul_left _ y⁻¹).mul_right _ y).map_eq)
      (integrable_of_compactSpace (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])))).2
  have h_integrand (k : maxCompactU ε) : f k * conj (ν.kTypeChar k) =
      (∫ y : maxCompactU ε, F y (y⁻¹ * k * y) ∂haarK ε) / ν.kTypeNormSq := by
    simp [F, kTypeChar, ← integral_conj, mul_div, mul_assoc, integral_const_mul]
  simp_rw [h_integrand, integral_div, h_skew, F, mul_comm]

/-- Orthogonality to the trivial character: `∫_K conj (kTypeChar ν)` is `1` for `ν = 0` and `0`
otherwise. -/
lemma integral_conj_kTypeChar :
    ∫ k : maxCompactU ε, 1 * conj (ν.kTypeChar k) ∂haarK ε = if ν = 0 then 1 else 0 := by
  refine .trans integral_mul_conj_kTypeChar ?_
  split_ifs with hν
  · simp [hν, kTypeNormSq, Pi.zero_def, GeneralLinearGroup.det_ne_zero]
  -- Left invariance under the torus gives `t ^ ν * I = I` for all `t`, which forces `I = 0`.
  let I : ℂ := ∫ k : maxCompactU ε, weightMinors ν k ∂haarK ε
  suffices hI : I = 0 by simp [integral_conj, I, hI]
  by_contra hI
  have h_eval (t : n → Circle) : torusEval t (.single ν I) = torusEval t (.single 0 I) := by
    simpa [torusEval, diagTorus, I, hI, GeneralLinearGroup.det_ne_zero, integral_const_mul] using
      integral_mul_left_eq_self (μ := haarK ε) (weightMinors ν ·) (diagTorusK t)
  exact hν (AddMonoidAlgebra.single_left_injective hI (eq_of_torusEval_eq h_eval))

end New.Orbital

/-!
## Orbital integrals times root products as Laurent polynomials

The idea: let D be a power of the product of `x_a - x_b` over `ε a ≠ ε b`, `l a < l b`. Then D Θ
converges and extends to a continuous class function on K. Its coefficients against the characters
of K are integers (`New.Orbital.exists_kType_multiplicity`) and square-summable, so only finitely
many are not zero.

Conventions: `ℂ[n → ℤ]` is the ring of Laurent polynomials, `P.coeff` the coefficient function,
`New.Orbital.torusEval x` evaluation at a point of the torus. `New.HCParam.rootProd l r` is the
product of `x_a - x_b` over the pairs with `r (ε a) (ε b)`, `l b < l a`. `New.Orbital.alternant ε μ`
is the alternant ∑ sgn(w) x^(μ ∘ w) over the permutations w that preserve `ε`; for injective `l`,
δ = `l.lowerCount Eq` is the exponent whose alternant is the Weyl denominator `l.rootProd Eq`.
-/

section OrbitalLaurent

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.AddMonoidAlgebra _root_.Equiv _root_.ConjAct _root_.InnerProductSpace _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap _root_.CStarRing _root_.Matrix.Norms.L2Operator _root_.Fintype _root_.Metric _root_.Int _root_.Finset.Int

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (l : New.HCParam ε)

/-- `P` is `D` times a formal series `t` with `t a = 1`, each of whose exponents occurs in the
alternant `New.Orbital.alternant ε μ` for some `μ` such that `μ - a` lies in the cone of positive
roots `New.HCParam.rootCone l`. -/
def New.Orbital.IsConeSeriesMultiple (a : n → ℤ) (D P : ℂ[n → ℤ]) : Prop :=
  ∃ t : (n → ℤ) → ℂ,
    (∀ γ : n → ℤ, P.coeff γ = D.coeff.sum fun (β : n → ℤ) (c : ℂ) ↦ c * t (-β + γ)) ∧
    t a = 1 ∧
    ∀ γ : n → ℤ, t γ ≠ 0 → ∃ μ : n → ℤ, (alternant ε μ).coeff γ ≠ 0 ∧ μ - a ∈ l.rootCone

/-- Let `n` be nonempty, `u` in `U(diag ε)` and `t` a point of the torus, and put `g = u⁻¹ t u`.
For the operator norms `(‖u‖ / 2)² |∏ (t_a - t_b)| ≤ (2 ‖g‖)^m`, the product being over the
`m` pairs in `oppositePairs ε`, those with `ε a = 1 ≠ ε b`. -/
lemma New.Orbital.sq_norm_mul_norm_prod_sub_le [Nonempty n] (u : USign ε) (t : n → Circle) :
    (‖u.val.val‖ / 2) ^ 2 * ‖∏ p ∈ oppositePairs ε, (t p.1 - t p.2 : ℂ)‖ ≤
      (2 * ‖(u⁻¹ * diagTorus ε t * u).val.val‖) ^ #(oppositePairs ε) := by
  -- Bound both sides against the principal minor on the signs + of ∏ (g - t_i) over ε i ≠ 1.
  set g : USign ε := u⁻¹ * diagTorus ε t * u
  -- `φ v = u⁻¹ diag(v) u`, so `φ t = g`
  let φ : (n → ℂ) →ₐ[ℂ] Matrix n n ℂ :=
    (MulSemiringAction.toAlgHom ℂ (Matrix n n ℂ) (toConjAct u.val⁻¹)).comp (diagonalAlgHom ℂ)
  have φ_eq (v : n → ℂ) : φ v = u⁻¹.val.val * diagonal v * u.val.val := rfl
  have norm_prod (s : Finset n) :
      ‖φ (∏ i ∈ s, ((t · : n → ℂ) - (t i).val • 1))‖ ≤ (‖g.val.val‖ + ‖g.val.val‖) ^ #s := by
    induction s using cons_induction with
    | empty => simp
    | cons i s hi ih => simp [ih, hi, show φ (t ·) = g.val.val from rfl, pow_succ', norm_smul,
        norm_mul_le_of_le, norm_sub_le_of_le, U.one_le_norm, Circle.norm_coe]
  calc
    _ ≤ ‖principalMinor (φ (∏ i with ε i ≠ 1, ((t · : n → ℂ) - (t i).val • 1))) (ε · = 1)‖ := by
      -- The matrix is u⁻¹ T u with T diagonal and zero on the signs -, so the minor factors. The
      -- minors of u and u⁻¹ are conjugate, with product of modulus at least (‖u‖ / 2)².
      grw [sq_le_norm_det_blockDiagPart, norm_det_blockDiagPart 1, φ_eq, principalMinor_mul,
        principalMinor_mul, U.principalMinor_coe_inv]
      · -- the minor of T is the product of the t_a - t_b
        simp [principalMinor_eq_det (x := diagonal _), oppositePairs, prod_product,
          ← diagonal_one, sub_ite, sq, mul_right_comm, prod_ite]
      · -- T is diagonal
        exact fun _ j k _ hj hk ↦ .inr (diagonal_apply_ne _ (by grind))
      · -- the columns of u⁻¹ T of sign - vanish
        exact fun _ j _ _ hj ↦ by simp [prod_eq_zero (i := j), hj]
    _ ≤ (2 * ‖g.val.val‖) ^ #(oppositePairs ε) := by
      -- a minor of size p of a product of q matrices of norm at most 2 ‖g‖
      grw [norm_principalMinor_le_pow, Fintype.card_subtype, norm_prod, ← two_mul, ← pow_mul]
      simp [oppositePairs, mul_comm]

/-- If all coefficients of a vector against an orthonormal family are integers, only finitely many
are not zero: they tend to zero by Bessel's inequality. -/
lemma New.Orbital.finite_support_inner_of_int {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} (hv : Orthonormal ℂ v) {x : H}
    (h_int : ∀ i : ι, ∃ z : ℤ, ⟪v i, x⟫_ℂ = z) :
    (Function.support fun i : ι ↦ ⟪v i, x⟫_ℂ).Finite := by
  have h_large : {i : ι | ¬‖⟪v i, x⟫_ℂ‖ ^ 2 < 1}.Finite :=
    (hv.inner_products_summable x).tendsto_cofinite_zero.eventually_lt_const one_pos
  refine h_large.subset fun i ↦ ?_
  obtain ⟨z, hz⟩ := h_int i
  simpa [hz] using mod_cast one_le_abs (z := z)

/-- The character `kTypeChar ν`, being a mean over conjugates, is a class function on K. -/
lemma New.Orbital.kTypeChar_mul_mul_inv (ν : n → ℤ) (y k : maxCompactU ε) :
    (toHCParam ε ν).kTypeChar (y * k * y⁻¹) = (toHCParam ε ν).kTypeChar k := by
  -- substitute `a ↦ y * a` in the mean over `a ∈ K` of `weightMinors ν (a⁻¹ * (y * k * y⁻¹) * a)`
  refine congrArg (fun I : ℂ ↦ I / _) ?_
  rw [← integral_mul_left_eq_self _ y]
  simp [mul_assoc]

/-- Weyl's formula for any exponent γ, for injective `l`. Let ν be dominant for K and let
δ = `l.lowerCount Eq`. If every function `t` antisymmetric under the Weyl group of K has
`t γ = s * t (ν + δ)`, then `s` times the character of ν is a Laurent polynomial `P` on the torus,
and the Weyl denominator `l.rootProd Eq` times `P` is the alternant of γ. -/
lemma New.Orbital.exists_alternant_eq_rootProd_mul {γ ν : n → ℤ} {s : ℤ} (hl : l.Injective)
    (hν : IsKDominant ε (-l) ν)
    (hs : ∀ t : (n → ℤ) → ℂ, IsWeylAntisymm ε t → t γ = s * t (ν + l.lowerCount Eq)) :
    ∃ P : ℂ[n → ℤ], (∀ (y : maxCompactU ε) (x : n → Circle),
        s * (toHCParam ε ν).kTypeChar (y * diagTorusK x * y⁻¹) = torusEval x P) ∧
      alternant ε γ = l.rootProd Eq * P := by
  obtain ⟨⟨P, hP⟩, formula⟩ := weyl_character_kTypeChar hl hν
  refine ⟨s * P, fun y x ↦ by simp [kTypeChar_mul_mul_inv, ← hP], eq_of_torusEval_eq fun x ↦ ?_⟩
  -- `γ ↦ torusEval x (alternant ε γ)` is antisymmetric, being a determinant
  have antisymm : IsWeylAntisymm ε fun γ ↦ torusEval x (alternant ε γ) := by
    simp +contextual [IsWeylAntisymm, torusEval_alternant, ← det_permute', submatrix, funext_iff]
  simp [hs _ antisymm, ← formula, hP, field]

/-- Let `h` be a continuous class function on K, and suppose that for each Laurent polynomial the
set `S` contains a class function equal on the torus to the mean of the polynomial over the Weyl
group W of K (the permutations that preserve `ε`). Then `h` is a uniform limit of functions
from `S`. -/
lemma New.Orbital.mem_closure_of_conj_eq {h : C(maxCompactU ε, ℂ)} {S : Set C(maxCompactU ε, ℂ)}
    (h_class : ∀ (y : maxCompactU ε) (x : n → Circle),
      h (y * diagTorusK x * y⁻¹) = h (diagTorusK x))
    (hS : ∀ p : ℂ[n → ℤ], ∃ f ∈ S, ∀ (y : maxCompactU ε) (x : n → Circle),
      f (y * diagTorusK x * y⁻¹) = ∑ w : {w : Perm n // ε ∘ w = ε},
        (card {w : Perm n // ε ∘ w = ε} : ℝ)⁻¹ • torusEval (x ∘ w.val) p) :
    h ∈ closure S := by
  refine Metric.mem_closure_iff.mpr fun r hr ↦ ?_
  -- Approximate `h` on the torus by a Laurent polynomial (Weierstrass), then average over W.
  obtain ⟨p, hp⟩ := denseRange_torusEval.exists_dist_lt (h.comp (mk diagTorusK)) hr
  obtain ⟨f, hfS, hf⟩ := hS p
  refine ⟨f, hfS, (dist_lt_iff hr).mpr fun k ↦ ?_⟩
  obtain ⟨y, x, rfl⟩ := exists_conj_diagTorusK k
  have : Nonempty {w : Perm n // ε ∘ w = ε} := ⟨1, rfl⟩
  -- `h` is constant on the W-orbit of x, so each value of p there is close to `h (diagTorusK x)`.
  have h_close (w : {w : Perm n // ε ∘ w = ε}) :
      torusEval (x ∘ w.val) p ∈ ball (h (diagTorusK x)) r := by
    rw [mem_ball', ← apply_comp_perm_of_conj_invariant _ w.prop h_class]
    exact (dist_lt_iff hr).mp hp (x ∘ w.val)
  -- The ball is convex, so it contains the mean of these values.
  rw [hf, h_class, dist_comm]
  exact (convex_ball _ r).sum_mem (by simp) (by simp) fun w _ ↦ h_close w

/-- Weyl's formula for a family of class functions: `X γ` is a class function on K that equals the
Laurent polynomial `Y γ` on the torus, and the Weyl denominator `l.rootProd Eq` times `Y γ` is
the alternant of γ. -/
structure New.Orbital.IsWeylFamily (X : (n → ℤ) → C(maxCompactU ε, ℂ))
    (Y : (n → ℤ) → ℂ[n → ℤ]) : Prop where
  /-- `X γ` is a class function with restriction `Y γ` to the torus. -/
  apply_conj (γ : n → ℤ) (y : maxCompactU ε) (x : n → Circle) :
    X γ (y * diagTorusK x * y⁻¹) = torusEval x (Y γ)
  /-- The alternant of γ is the Weyl denominator times `Y γ`. -/
  alternant_eq (γ : n → ℤ) : alternant ε γ = l.rootProd Eq * Y γ

namespace New.Orbital.IsWeylFamily

variable {l : New.HCParam ε} {X : (n → ℤ) → C(maxCompactU ε, ℂ)} {Y : (n → ℤ) → ℂ[n → ℤ]}

/-- Let `X`, `Y` satisfy Weyl's formula (`IsWeylFamily`). Replacing each monomial `x ^ γ` of `p`
by `Y γ` and multiplying by the Weyl denominator antisymmetrises `p` over the Weyl group
of K. -/
lemma torusEval_rootProd_mul (hXY : IsWeylFamily l X Y) (p : ℂ[n → ℤ]) (x : n → Circle) :
    torusEval x (l.rootProd Eq * Finsupp.linearCombination ℂ Y p.coeff) =
      ∑ w : {w : Perm n // ε ∘ w = ε}, w.val.sign * torusEval (x ∘ w.val) p := by
  have alternant_eval (γ : n → ℤ) : torusEval x (alternant ε γ) =
      ∑ w : {w : Perm n // ε ∘ w = ε}, (w.val.sign : ℂ) * ∏ i, (x (w.val i) : ℂ) ^ γ i := by
    rw [← sum_subtype {w : Perm n | ε ∘ w = ε} (by simp)
      (fun w ↦ (w.sign : ℂ) * ∏ i, (x (w i) : ℂ) ^ γ i)]
    simp [torusEval_alternant, det_apply', Fintype.prod_ite_zero, ← sum_filter, funext_iff]
  calc
    _ = ∑ γ ∈ p.coeff.support, p.coeff γ * torusEval x (alternant ε γ) := by
      simp [Finsupp.linearCombination_apply, hXY.alternant_eq, Finsupp.sum, mul_sum]
    _ = _ := by
      simp_rw [alternant_eval, mul_sum]
      rw [sum_comm]
      simp [torusEval, lift_apply', Finsupp.sum, mul_sum, mul_left_comm]

/-- Let `X`, `Y` satisfy Weyl's formula and let `l` be injective. If the antisymmetrisation of
`p` over the Weyl group of K is the Weyl denominator times `q` on the torus, then the combination
of the `X γ` with the coefficients of `p` is `q` on the torus. -/
lemma linearCombination_apply_conj (hXY : IsWeylFamily l X Y) (hl : l.Injective) {p q : ℂ[n → ℤ]}
    (hpq : ∀ x : n → Circle, ∑ w : {w : Perm n // ε ∘ w = ε}, w.val.sign * torusEval (x ∘ w.val) p =
      torusEval x (l.rootProd Eq * q))
    (y : maxCompactU ε) (x : n → Circle) :
    Finsupp.linearCombination ℂ X p.coeff (y * diagTorusK x * y⁻¹) = torusEval x q := by
  have zero_dominant : IsKDominant ε (-l) 0 := fun _ _ _ _ ↦ le_rfl
  have denominator_ne : l.rootProd Eq ≠ 0 := fun h_zero ↦ by
    simpa [hXY.alternant_eq, h_zero] using
      alternant_coeff_of_isKDominant hl zero_dominant zero_dominant
  have q_eq : Finsupp.linearCombination ℂ Y p.coeff = q := mul_left_cancel₀ denominator_ne <|
    eq_of_torusEval_eq fun x ↦ (hXY.torusEval_rootProd_mul p x).trans (hpq x)
  simp [Finsupp.linearCombination_apply, hXY.apply_conj, ← q_eq, Finsupp.sum]

/-- Let `X`, `Y` satisfy Weyl's formula and let `l` be injective. The combination of the `X γ`
with the coefficients of `l.rootProd Eq * p` is, on the torus, the symmetrisation of `p` over the
Weyl group of K, because the Weyl denominator is antisymmetric. -/
lemma linearCombination_rootProd_mul_apply_conj (hXY : IsWeylFamily l X Y) (hl : l.Injective)
    (p : ℂ[n → ℤ]) (y : maxCompactU ε) (x : n → Circle) :
    Finsupp.linearCombination ℂ X (l.rootProd Eq * p).coeff (y * diagTorusK x * y⁻¹) =
      ∑ w : {w : Perm n // ε ∘ w = ε}, torusEval (x ∘ w.val) p := by
  simp_rw [torusEval_comp_perm, ← map_sum]
  refine hXY.linearCombination_apply_conj hl (fun x ↦ ?_) y x
  have denominator_comp (w : {w : Perm n // ε ∘ w = ε}) :
      torusEval (x ∘ w.val) (alternant ε (l.lowerCount Eq)) =
        w.val.sign * torusEval x (alternant ε (l.lowerCount Eq)) :=
    (torusEval_comp_eq_mul_iff _).2 (isWeylAntisymm_alternant _ w.2) x
  simp [weyl_denominator hl, ← torusEval_comp_perm, ← mul_assoc, ← cast_mul, denominator_comp,
    mul_sum]

/-- Let `X`, `Y` satisfy Weyl's formula and let `l` be injective. A Laurent polynomial `D` that
is symmetric under the Weyl group of K extends from the torus to a continuous class function
on K. -/
lemma exists_apply_conj_eq (hXY : IsWeylFamily l X Y) (hl : l.Injective) {D : ℂ[n → ℤ]}
    (hD : ∀ w : Perm n, ε ∘ w = ε → ∀ x : n → Circle, torusEval (x ∘ w) D = torusEval x D) :
    ∃ d : C(maxCompactU ε, ℂ), ∀ (y : maxCompactU ε) (x : n → Circle),
      d (y * diagTorusK x * y⁻¹) = torusEval x D := by
  let W : Type := {w : Perm n // ε ∘ w = ε}
  have : Nonempty W := ⟨1, rfl⟩
  refine ⟨Finsupp.linearCombination ℂ X (l.rootProd Eq * (card W : ℂ)⁻¹ • D).coeff, fun y x ↦ ?_⟩
  simp [W, hXY.linearCombination_rootProd_mul_apply_conj hl, fun w : W ↦ hD w.val w.2 x]

/-- Brauer's rule. Let `l` be injective, and let `X`, `Y` be a Weyl family for `l`: each `X γ` is a
continuous class function on K = U(diag ε) ∩ U(n) that equals the Laurent polynomial `Y γ` on the
diagonal torus, and the Weyl denominator of `l` times `Y γ` is the alternant of `γ`. If a continuous
`d` on K satisfies `d (y diag(x) y⁻¹) = D(x)` for a Laurent polynomial `D = ∑ a_β x ^ β`, then
`⟪X γ, d f⟫ = ∑ a_β ⟪X (-β + γ), f⟫` in L²(K) for the Haar measure of mass one. -/
lemma inner_toLp_mul (hXY : IsWeylFamily l X Y) (hl : l.Injective) {d : C(maxCompactU ε, ℂ)}
    {D : ℂ[n → ℤ]}
    (hd : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = torusEval x D)
    (γ : n → ℤ) (f : C(maxCompactU ε, ℂ)) :
    ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (X γ), toLp (E := ℂ) 2 (haarK ε) ℂ (d * f)⟫_ℂ =
      D.coeff.sum fun (β : n → ℤ) (a : ℂ) ↦
        a * ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (X (-β + γ)), toLp (E := ℂ) 2 (haarK ε) ℂ f⟫_ℂ := by
  -- `S` is the conjugate of `D` on the torus, and `conj d * X γ` is the combination of the `X β`
  -- with the coefficients of `S * x ^ γ`.
  let S : ℂ[n → ℤ] := D.coeff.sum fun β a ↦ .single (-β) (star a)
  have hS (x : n → Circle) : torusEval x S = star (torusEval x D) := by
    simp [S, torusEval, lift_apply' _ D, ← Circle.coe_inv_eq_conj, Finsupp.sum]
  have alternant_sum (x : n → Circle) : torusEval x (l.rootProd Eq * Y γ) =
      ∑ w : {w : Perm n // ε ∘ w = ε}, w.val.sign * torusEval (x ∘ w.val) (.single γ 1) := by
    simpa using hXY.torusEval_rootProd_mul (.single γ 1) x
  have S_apply (y : maxCompactU ε) (x : n → Circle) :
      Finsupp.linearCombination ℂ X (S * .single γ 1).coeff (y * diagTorusK x * y⁻¹) =
        torusEval x (S * Y γ) := by
    refine hXY.linearCombination_apply_conj hl (fun x ↦ ?_) y x
    rw [mul_left_comm, map_mul _ S, alternant_sum, mul_sum]
    exact sum_congr rfl fun w _ ↦ by
      simp [hS, apply_comp_perm_of_conj_invariant _ w.2 hd, mul_left_comm]
  calc
    _ = ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (Finsupp.linearCombination ℂ X (S * .single γ 1).coeff),
          toLp (E := ℂ) 2 (haarK ε) ℂ f⟫_ℂ := by
      simp_rw [inner_toLp]
      congr with k
      obtain ⟨y, x, rfl⟩ := exists_conj_diagTorusK k
      rw [S_apply, ContinuousMap.mul_apply, hd, hXY.apply_conj]
      simp [hS, mul_left_comm, mul_assoc]
    _ = _ := by simp [S, sum_mul, sum_inner, Finsupp.sum, inner_smul_left]

/-- Completeness. Let `X`, `Y` satisfy Weyl's formula, let `l` be injective and let `e` be an
orthonormal family in L²(K) whose span contains every `X γ`. A continuous class function with
finitely many coefficients `a i` against `e` is `∑ a i • e i`. -/
lemma eq_linearCombination (hXY : IsWeylFamily l X Y) (hl : l.Injective) {ι : Type*}
    {e : ι → C(maxCompactU ε, ℂ)} (he : Orthonormal ℂ (toLp (E := ℂ) 2 (haarK ε) ℂ ∘ e))
    (hX : ∀ γ : n → ℤ, X γ ∈ Submodule.span ℂ (Set.range e)) {h : C(maxCompactU ε, ℂ)}
    (h_class : ∀ (y : maxCompactU ε) (x : n → Circle),
      h (y * diagTorusK x * y⁻¹) = h (diagTorusK x)) {a : ι →₀ ℂ}
    (ha : ∀ i : ι, a i = ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (e i), toLp (E := ℂ) 2 (haarK ε) ℂ h⟫_ℂ) :
    h = Finsupp.linearCombination ℂ e a := by
  -- The inner product `A` with r = h - ∑ a_i e_i kills every `X γ`, hence `h`, which is a uniform
  -- limit of combinations of the `X γ` (Weierstrass on the torus); so r = 0.
  let L : C(maxCompactU ε, ℂ) →L[ℂ] Lp ℂ 2 (haarK ε) := toLp 2 (haarK ε) ℂ
  let r : C(maxCompactU ε, ℂ) := h - Finsupp.linearCombination ℂ e a
  let A : C(maxCompactU ε, ℂ) →L⋆[ℂ] ℂ := innerSLFlip ℂ (L r) ∘SL L
  have A_e (i : ι) : A (e i) = 0 := by
    have inner_sum_eq : ⟪L (e i), L (Finsupp.linearCombination ℂ e a)⟫_ℂ = a i := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using he.inner_right_finsupp a i
    change ⟪L (e i), L r⟫_ℂ = 0
    rw [map_sub, inner_sub_right, inner_sum_eq, ha, sub_self]
  have A_X (γ : n → ℤ) : X γ ∈ A.ker := Submodule.span_le.2 (Set.range_subset_iff.2 A_e) (hX γ)
  have h_mem : h ∈ A.ker := by
    refine A.isClosed_ker.closure_subset (mem_closure_of_conj_eq h_class fun p ↦ ?_)
    -- the combination of the `X γ` that is the mean of p over W on the torus
    let q : ℂ[n → ℤ] := l.rootProd Eq * (card {w : Perm n // ε ∘ w = ε} : ℝ)⁻¹ • p
    refine ⟨Finsupp.linearCombination ℂ X q.coeff, ?_, fun y x ↦ ?_⟩
    · rw [Finsupp.linearCombination_apply]
      exact A.ker.sum_mem fun γ _ ↦ A.ker.smul_mem _ (A_X γ)
    · simp only [q, hXY.linearCombination_rootProd_mul_apply_conj hl, AlgHom.map_smul_of_tower]
  have A_r : A r = 0 := sub_mem h_mem (by simp [Finsupp.linearCombination_apply, A_e, Finsupp.sum])
  have L_r : L r = 0 := inner_self_eq_zero.1 A_r
  exact sub_eq_zero.1 ((map_eq_zero_iff L (toLp_injective _)).1 L_r)

/-- Let `X`, `Y` satisfy Weyl's formula. On the torus, a combination of alternants is the Weyl
denominator times the same combination of the class functions `X γ`. -/
lemma torusEval_linearCombination_alternant (hXY : IsWeylFamily l X Y) {ι : Type*}
    (μ : ι → n → ℤ) (a : ι →₀ ℂ) (y : maxCompactU ε) (x : n → Circle) :
    torusEval x (Finsupp.linearCombination ℂ (fun i : ι ↦ alternant ε (μ i)) a) =
      torusEval x (l.rootProd Eq) *
        Finsupp.linearCombination ℂ (fun i : ι ↦ X (μ i)) a (y * diagTorusK x * y⁻¹) := by
  simp [Finsupp.linearCombination_apply, hXY.alternant_eq, hXY.apply_conj, mul_left_comm,
    Finsupp.sum, mul_sum]

end New.Orbital.IsWeylFamily

/-- Straightening of exponents: every function `t` antisymmetric under the Weyl group of K has
`t γ = s γ * t (ν γ + δ)` with `ν γ` dominant, where δ = `l.lowerCount Eq`. -/
structure New.Orbital.IsStraightening (s : (n → ℤ) → ℤ) (ν : (n → ℤ) → n → ℤ) : Prop where
  /-- `ν γ` is dominant for K, so it is the highest weight of a K-type. -/
  isKDominant (γ : n → ℤ) : IsKDominant ε (-l) (ν γ)
  /-- The value of an antisymmetric function at γ is `s γ` times its value at `ν γ + δ`. -/
  apply_eq (γ : n → ℤ) (t : (n → ℤ) → ℂ) (ht : IsWeylAntisymm ε t) :
    t γ = s γ * t (ν γ + l.lowerCount Eq)

/-- The virtual character of K attached to the exponent γ: `s γ` times `kTypeChar (ν γ)`, which
is the character of the K-type with highest weight `ν γ` when this weight is dominant. -/
noncomputable def New.Orbital.virtualChar (ε : n → ℤˣ) (s : (n → ℤ) → ℤ) (ν : (n → ℤ) → n → ℤ)
    (γ : n → ℤ) : C(maxCompactU ε, ℂ) :=
  (s γ : ℂ) • (toHCParam ε (ν γ)).kTypeChar

namespace New.Orbital.IsStraightening

variable {l : New.HCParam ε} {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}

/-- For a straightening `s`, `ν`, injective `l` and dominant μ, the coefficient of `x ^ γ` in
the alternant of μ + δ, where δ = `l.lowerCount Eq`, is `s γ` if `ν γ = μ` and `0` otherwise. -/
lemma coeff_alternant (hs : IsStraightening l s ν) (hl : l.Injective) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) (γ : n → ℤ) :
    (alternant ε (μ + l.lowerCount Eq)).coeff γ = s γ * if ν γ = μ then 1 else 0 := by
  rw [hs.apply_eq γ _ isWeylAntisymm_alternant,
    alternant_coeff_of_isKDominant hl hμ (hs.isKDominant γ)]

/-- For a straightening `s`, `ν` and injective `l`, an exponent `μ + δ` with μ dominant is
already straight: its weight is μ and its sign is `1`. Here δ = `l.lowerCount Eq`. -/
lemma apply_add_lowerCount (hs : IsStraightening l s ν) (hl : l.Injective) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) : ν (μ + l.lowerCount Eq) = μ ∧ s (μ + l.lowerCount Eq) = 1 := by
  simpa [hs.coeff_alternant hl hμ, ite_eq_iff] using
    alternant_coeff_of_isKDominant hl hμ hμ

/-- For a straightening `s`, `ν` of exponents and injective `l`, the virtual characters
`s γ • kTypeChar (ν γ)` satisfy Weyl's formula for suitable Laurent polynomials `Y γ`. -/
lemma exists_isWeylFamily (hs : IsStraightening l s ν) (hl : l.Injective) :
    ∃ Y : (n → ℤ) → ℂ[n → ℤ], IsWeylFamily l (virtualChar ε s ν) Y := by
  choose Y hY alt_eq using fun γ ↦ exists_alternant_eq_rootProd_mul l hl (hs.isKDominant γ)
    (hs.apply_eq γ)
  exact ⟨Y, by simpa [virtualChar] using hY, alt_eq⟩

/-- For a straightening `s`, `ν` of exponents and injective `l`, the inner product in L²(K) of
the virtual characters of γ and μ is the coefficient of `x ^ γ` in the alternant of μ. -/
lemma inner_virtualChar (hs : IsStraightening l s ν) (hl : l.Injective) (γ μ : n → ℤ) :
    ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν γ),
      toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν μ)⟫_ℂ = (alternant ε μ).coeff γ := by
  -- Brauer's rule with d the virtual character of μ and f = 1; by orthogonality to the trivial
  -- character, the coefficients of 1 are those of the Weyl denominator.
  have inner_one (β : n → ℤ) :
      ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν β), toLp (E := ℂ) 2 (haarK ε) ℂ 1⟫_ℂ =
        (alternant ε (l.lowerCount Eq)).coeff β := by
    rw [← zero_add (l.lowerCount Eq), hs.coeff_alternant hl (fun _ _ _ _ ↦ le_rfl),
      ← integral_conj_kTypeChar (ε := ε)]
    simp [virtualChar, inner_smul_left, inner_toLp]
  obtain ⟨Y, hY⟩ := hs.exists_isWeylFamily hl
  calc
    _ = (Y μ).coeff.sum fun (β : n → ℤ) (c : ℂ) ↦
        c * (alternant ε (l.lowerCount Eq)).coeff (-β + γ) := by
      rw [← mul_one (virtualChar ε s ν μ), hY.inner_toLp_mul hl (hY.apply_conj μ)]
      simp only [inner_one]
    _ = _ := by rw [hY.alternant_eq μ, weyl_denominator hl, mul_comm, coeff_mul_apply_left]

/-- For a straightening `s`, `ν` of exponents and injective `l`, the virtual characters of the
exponents μ + δ with μ dominant, that is, the characters of the K-types, are orthonormal
in L²(K). Here δ = `l.lowerCount Eq`. -/
lemma orthonormal_virtualChar (hs : IsStraightening l s ν) (hl : l.Injective) :
    Orthonormal ℂ (toLp (E := ℂ) 2 (haarK ε) ℂ ∘
      fun μ : {μ : n → ℤ // IsKDominant ε (-l) μ} ↦ virtualChar ε s ν (μ + l.lowerCount Eq)) := by
  refine orthonormal_iff_ite.2 fun i j ↦ ?_
  simp [hs.inner_virtualChar hl, hs.apply_add_lowerCount hl i.2, hs.coeff_alternant hl j.2,
    Subtype.ext_iff]

/-- For a straightening `s`, `ν` of exponents and injective `l`, every virtual character is in
the span of the characters of the K-types. -/
lemma virtualChar_mem_span (hs : IsStraightening l s ν) (hl : l.Injective) (γ : n → ℤ) :
    virtualChar ε s ν γ ∈ Submodule.span ℂ (Set.range fun μ : {μ : n → ℤ // IsKDominant ε (-l) μ} ↦
      virtualChar ε s ν (μ + l.lowerCount Eq)) := by
  rw [show virtualChar ε s ν γ = (s γ : ℂ) • virtualChar ε s ν (ν γ + l.lowerCount Eq) by
    simp [virtualChar, hs.apply_add_lowerCount hl (hs.isKDominant γ)]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨ν γ, hs.isKDominant γ⟩, rfl⟩)

end New.Orbital.IsStraightening

/-- Let the class function `d` on K equal `D` on the torus, let `ψ g k = l.dsCoeff (g⁻¹ k g)` and
let `g ↦ d * ψ g` be integrable. Its integral over G is then a class function on K, equal on the
torus to `D` times the orbital integral of the discrete series coefficient `l.dsCoeff`. -/
lemma New.Orbital.integral_mul_dsCoeff_apply_conj {d : C(maxCompactU ε, ℂ)} {D : ℂ[n → ℤ]}
    (hd : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = torusEval x D)
    {ψ : C(USign ε, C(maxCompactU ε, ℂ))}
    (hψ : ∀ (g : USign ε) (k : maxCompactU ε), ψ g k = l.dsCoeff (g⁻¹ * k * g :))
    (h_int : Integrable fun g : USign ε ↦ d * ψ g) (y : maxCompactU ε) (x : n → Circle) :
    (∫ g : USign ε, d * ψ g) (y * diagTorusK x * y⁻¹) =
      torusEval x D * ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :) := by
  -- Evaluate under the integral, then substitute `g ↦ y g`.
  simp_rw [integral_apply h_int, ContinuousMap.mul_apply, hd, hψ]
  rw [integral_const_mul, ← integral_mul_left_eq_self _ y.val]
  simp [mul_assoc]

/-- Let `ψ g k = l.dsCoeff (g⁻¹ k g)`, let `d` be a class function on K that equals `D` on the
torus, with `g ↦ d * ψ g` integrable, and let `m γ` be the formal degree times the integral over G
of the coefficient of `ψ g` against the character of `ν γ`, assumed integrable. Let `l` be
injective and let the virtual characters of `s`, `ν` satisfy Weyl's formula. Then the inner product
in L²(K) of the virtual character of γ with `l.formalDegree • ∫ d * ψ g` is
`∑ D_β s (-β + γ) m (-β + γ)`, by Brauer's rule. -/
lemma New.Orbital.inner_virtualChar_formalDegree_smul_integral (hl : l.Injective)
    {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ} {Y : (n → ℤ) → ℂ[n → ℤ]}
    (hXY : IsWeylFamily l (virtualChar ε s ν) Y) {d : C(maxCompactU ε, ℂ)} {D : ℂ[n → ℤ]}
    (hd : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = torusEval x D)
    {ψ : C(USign ε, C(maxCompactU ε, ℂ))}
    (hψ : ∀ (g : USign ε) (k : maxCompactU ε), ψ g k = l.dsCoeff (g⁻¹ * k * g :))
    (h_int : Integrable fun g : USign ε ↦ d * ψ g) {m : (n → ℤ) → ℕ}
    (int_m : ∀ γ : n → ℤ, Integrable fun g : USign ε ↦ ∫ k : maxCompactU ε,
      l.dsCoeff (g⁻¹ * k * g :) * starRingEnd ℂ ((toHCParam ε (ν γ)).kTypeChar k) ∂haarK ε)
    (hm : ∀ γ : n → ℤ, l.formalDegree * ∫ g : USign ε, ∫ k : maxCompactU ε,
      l.dsCoeff (g⁻¹ * k * g :) * starRingEnd ℂ ((toHCParam ε (ν γ)).kTypeChar k) ∂haarK ε = m γ)
    (γ : n → ℤ) :
    ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν γ),
      toLp (E := ℂ) 2 (haarK ε) ℂ (l.formalDegree • ∫ g : USign ε, d * ψ g)⟫_ℂ =
        D.coeff.sum fun (β : n → ℤ) (c : ℂ) ↦ c * (s (-β + γ) * m (-β + γ)) := by
  let L : C(maxCompactU ε, ℂ) →L[ℂ] Lp ℂ 2 (haarK ε) := toLp 2 (haarK ε) ℂ
  have inner_ψ (β : n → ℤ) (g : USign ε) : ⟪L (virtualChar ε s ν β), L (ψ g)⟫_ℂ =
      s β * ∫ k, l.dsCoeff (g⁻¹ * k * g :) *
        starRingEnd ℂ ((toHCParam ε (ν β)).kTypeChar k) ∂haarK ε := by
    simp [L, virtualChar, hψ, inner_smul_left, inner_toLp, ← integral_const_mul]
  -- move the inner product under the integral, then integrate Brauer's rule term by term
  have swap : ⟪L (virtualChar ε s ν γ), L (∫ g, d * ψ g)⟫_ℂ =
      ∫ g, ⟪L (virtualChar ε s ν γ), L (d * ψ g)⟫_ℂ :=
    ((innerSL ℂ _ ∘L L).integral_comp_comm h_int).symm
  rw [L.map_smul_of_tower, inner_smul_right_eq_smul, swap]
  simp only [L, hXY.inner_toLp_mul hl hd, Finsupp.sum] at inner_ψ ⊢
  simp only [inner_ψ]
  rw [integral_finsetSum _ fun β _ ↦ ((int_m _).const_mul _).const_mul _]
  simp [← hm, integral_const_mul, mul_sum, mul_left_comm]

/-- The powers of `l.rootProd r` have integer coefficients. -/
lemma New.Orbital.exists_int_rootProd_pow (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] (N : ℕ) :
    ∃ Z : ℤ[n → ℤ], mapRingHom (n → ℤ) (castRingHom ℂ) Z = l.rootProd r ^ N :=
  ⟨(∏ a, ∏ b with r (ε a) (ε b) ∧ l b < l a,
    (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1)) ^ N, by simp [HCParam.rootProd]⟩

/-- The Laurent polynomial `P` is `Vc D Θ`. Here Θ(x) = deg ∫ ψ(g⁻¹ x g) dg is the normalised
orbital integral of ψ = `l.dsCoeff` on the diagonal torus, `Vc = l.rootProd Eq` is the Weyl
denominator of K, Λ = `l.lowestKType` and δ = `l.lowerCount Eq`. -/
structure New.Orbital.IsOrbitalLaurent (D P : ℂ[n → ℤ]) : Prop where
  /-- `P` is antisymmetric under the Weyl group of K. -/
  antisymm : IsWeylAntisymm ε P.coeff
  /-- On the torus, `P = Vc D Θ`. -/
  torusEval_eq (x : n → Circle) : torusEval x P = torusEval x (l.rootProd Eq * D) *
    (l.formalDegree * ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :))
  /-- `P` is `D` times a series with coefficient `1` at Λ + δ that lives in the Weyl translates
  of Λ + δ + `l.rootCone`. -/
  isConeSeriesMultiple : IsConeSeriesMultiple l (l.lowestKType + l.lowerCount Eq) D P

end OrbitalLaurent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.Grading
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.RingHom end GRHReadable.RingHom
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

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space

variable {E : Type*} [Field E] [CMType E] {ι X : Type _} [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)
  {ι' : Type*} [Fintype ι']

/-! ### Degrees and rational coordinates -/

namespace Grading

/-! ### The unipotent and Bessel subgroups -/

attribute [local simp] _root_.GRHReadable.New.Grading.mem_besselGroup_iff_sub_one
/-- The embedding `Y.inclX` sends the rational points of the standard definite space on `X` to
rational points in the Bessel subgroup. -/
lemma inclX_mem_ratBessel {a : G E (1 : X → ℤˣ)} (ha : a ∈ (stdSpace E X).Γ) :
    Y.inclX a ∈ Y.ratBessel := by
  refine ⟨mem_Gamma_iff_ratCoordMatrix.2 fun i k ↦ ?_, Y.inclX_mem_besselGroup a⟩
  -- The entries are those of `a` on the `X`-block, and `0` or `1` elsewhere.
  rw [ratCoordMatrix_inclX]
  obtain ⟨x | b, rfl⟩ := Y.indexEquiv.surjective i <;>
    obtain ⟨y | c, rfl⟩ := Y.indexEquiv.surjective k
  · simpa using mem_Gamma_iff_ratCoordMatrix.1 ha x y
  all_goals simp [Matrix.one_apply, apply_ite]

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

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.New _root_.GRHReadable.New.Space

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

namespace New.Space

/-- The finite part of the matrix of g in rational coordinates is the matrix of the finite component
of g in rational coordinates. -/
lemma ratCoordMatrixFin_snd (g : G E ε) :
    V.ratCoordMatrixFin g.2 =
      (V.ratCoordMatrix g).map (snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) := by
  simp_rw [ratCoordMatrix_eq, Matrix.map_mul]
  rfl

/-- For g in G_f, the matrix of (1, g) in rational coordinates is the identity at the infinite
places and `V.ratCoordMatrixFin g` at the finite places. -/
lemma ratCoordMatrix_inr (g : Gf E ι) (a b : ι) :
    V.ratCoordMatrix (1, g) a b =
      ((1 : Matrix ι ι (NumberField.InfinitePlace E → ℂ)) a b, V.ratCoordMatrixFin g a b) := by
  -- The finite part is `ratCoordMatrixFin_snd`; the infinite part is that of `V.x * V.x⁻¹ = 1`.
  have h_inf : ((V.x.1 * V.x⁻¹.1) a b).1 = ((1 : Matrix ι ι (𝔸 E)) a b).1 := by rw [V.x.mul_inv]
  refine Prod.ext ?_ (by simp [ratCoordMatrixFin_snd (1, g)])
  simpa [ratCoordMatrix_eq, mul_apply, Prod.fst_sum, funext_iff, apply_ite,
    Matrix.one_apply] using h_inf

end New.Space namespace New

namespace Grading

/-- The finite Bessel subgroup is closed. -/
instance instIsClosedGfCoeSubgroupBesselFin : IsClosed (Y.besselFin : Set (Gf E ι)) :=
  Y.isClosed_besselGroup.preimage_of_continuous (f := fun g ↦ (1, g))

end Grading

end New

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
-- module Solutions.GRHReadable.Lib.Weil.Periods.BesselIntegral
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

/-- A matrix over `E` can be defined by downward recursion on a level `w : ι → ℤ`. Let `n - 1`
strictly lower the level (its entry `(i, l)` vanishes unless `w i < w l`), and let `q : 𝔸 E → E`
be any map. Then some `Z` is the identity on and below the diagonal blocks of `w`, and each entry
of `Z` above them is `q` of the same entry of `(n - 1) * Z`. -/
lemma exists_matrix_eq_ite_of_sub_one_lowers (w : ι → ℤ) (q : 𝔸 E → E)
    {n : Matrix ι ι (𝔸 E)} (hn : ∀ i l : ι, ¬w i < w l → (n - 1) i l = 0) :
    ∃ Z : Matrix ι ι E, ∀ i k : ι,
      Z i k = if w k ≤ w i then (1 : Matrix ι ι E) i k else q (((n - 1) * Z.map toAdele) i k) := by
  -- Row `i` of `Z` is computed from the rows `l` with `w i < w l`. This relation is well founded
  -- as `ι` is finite: use the preorder pulled back along `w`.
  have wf : WellFounded (fun l i : ι ↦ w i < w l) := by
    let := Preorder.lift w
    exact wellFounded_gt
  let step (k i : ι) (Z : ∀ l : ι, w i < w l → E) : E :=
    if w k ≤ w i then (1 : Matrix ι ι E) i k
    else q (∑ l : ι, (n - 1) i l * if h : w i < w l then toAdele (Z l h) else 0)
  let Z : Matrix ι ι E := fun i k ↦ wf.fix (step k) i
  refine ⟨Z, fun i k ↦ ?_⟩
  -- Only the rows `l` with `w i < w l` enter the sum, since `(n - 1) i l = 0` for the others.
  have h_sum : (∑ l : ι, (n - 1) i l * if h : w i < w l then toAdele (Z l k) else 0) =
      ((n - 1) * Z.map toAdele) i k := by
    rw [mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h : w i < w l
    · rw [dite_eq_left h, Matrix.map_apply]
    · rw [dite_eq_right h, hn i l h, zero_mul, zero_mul]
  rw [← h_sum]
  exact wf.fix_eq (step k) i

/-- A rational unitriangular matrix moves `n` to bounded entries. Let `q a` be a rational shift of
each adele `a` into `A` (`toAdele (q a) + a ∈ A`), and let `n - 1` strictly lower the level `w`.
Then some rational `r`, unitriangular for `w`, makes every entry of `n * r` equal to `0`, `1` or an
element of `A`. -/
lemma exists_unitriangular_mul_map_mem_matrix (w : ι → ℤ) {A : Set (𝔸 E)} {q : 𝔸 E → E}
    (hq : ∀ a : 𝔸 E, toAdele (q a) + a ∈ A) (n : Matrix ι ι (𝔸 E))
    (hn : ∀ i l : ι, ¬w i < w l → (n - 1) i l = 0) :
    ∃ r ∈ unitriangular w E,
      n * (r : Matrix ι ι E).map toAdele ∈ (insert 0 (insert 1 A)).matrix := by
  -- `Z` is the identity on and below the diagonal blocks, and above them each entry of `Z` is the
  -- rational shift of the entry of `(n - 1) * Z`; so `n * Z = Z + (n - 1) * Z` has entries in `A`
  -- above the diagonal blocks, and those of `1` on and below them.
  obtain ⟨Z, hZ⟩ := exists_matrix_eq_ite_of_sub_one_lowers w q hn
  have Z_tri (i k : ι) (h : w k ≤ w i) : Z i k = (1 : Matrix ι ι E) i k :=
    (hZ i k).trans (ite_eq_left h)
  have Z_det : IsUnit Z.det := by
    rw [det_eq_one_of_unitriangular Z_tri]
    exact isUnit_one
  obtain ⟨r, rfl⟩ : IsUnit Z := (isUnit_iff_isUnit_det Z).mpr Z_det
  refine ⟨r, mem_agreeWithOneOn.mpr Z_tri, fun i k ↦ ?_⟩
  have h_entry_eq : (n * (r : Matrix ι ι E).map toAdele) i k =
      toAdele ((r : Matrix ι ι E) i k) + ((n - 1) * (r : Matrix ι ι E).map toAdele) i k := by
    simp [sub_mul]
  rw [h_entry_eq, hZ i k]
  split_ifs with h
  · -- On and below the diagonal blocks `(n - 1) * r` vanishes, and `n * r` has the entries of `1`.
    have h_sub_one_mul_eq_zero : ((n - 1) * (r : Matrix ι ι E).map toAdele) i k = 0 := by
      rw [mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : w i < w l
      · have hlk : l ≠ k := by grind
        rw [Matrix.map_apply, Z_tri l k (h.trans hl.le), one_apply_ne hlk, map_zero, mul_zero]
      · rw [hn i l hl, zero_mul]
    simp [h_sub_one_mul_eq_zero, apply_ite, one_apply]
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hq _))

/-- The measure on the Bessel (Fourier–Jacobi) subgroup B of Y that computes integrals over the
quotient of B by its rational points: Haar measure times a chosen cutoff. -/
noncomputable abbrev besselMeasure : Measure Y.besselGroup :=
  (Y.ratBessel.subgroupOf Y.besselGroup).quotMeasure haar

end New.Grading

/-!
## Rational maps surviving unipotent twists

`New.Grading.gradeOf` is the weight of a basis vector and `New.Grading.stringReversal` the dual
index. `New.HasDegreeGe w' w d x` says that `x` raises weights by at least `d`.
`New.Space.formAdjoint` is the adjoint `†`. `New.Grading.stringMap` is the standard map `T` of
degree `-1`. `New.Grading.AgreesWithStringMap` is agreement with `T` in negative degree on the
vectors of positive weight.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.PointLattice
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

namespace Space

variable {ε : ι → ℤˣ} (V : Space E ι ε)

/-- The hermitian form of `V` on finite adelic vectors, conjugate linear in the first variable. -/
def formFin (y z : ι → 𝔸f E) : 𝔸f E := star y ⬝ᵥ V.J.map (algebraMap E (𝔸f E)) *ᵥ z

end Space

end

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Gains
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.extendGL_mul_inclMatrix _root_.GRHReadable.New.inclMatrix_transpose_mul_self _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Two frames: separation and the gains at one position

A weight made of depths separates the two frames. At a fixed position the form then gains from a
frequency, from two different heads, or from a deep vector. Throughout, θ_l is `F.floorMeasure l`,
and w_p is the Weyl element `weylElem j p` of a head `p` of length `j`.

Notions from other files:
* `PlaceData.IsNear`: `g` is near at `j` if `partialUnitriangularGroup j` moves it into the box
  `F.boxSet`.
* `PlaceData.partialCorrelation`, `PlaceData.pivotL1Norm`: the correlation of a kernel from floor
  `j` on, and the integral over floor `j` (the pivot) of the modulus of the correlation from floor
  `j + 1` on.
* `PlaceData.depthWeight`, `PlaceData.weightedSquareSum`: the product of the powers depth^(-s) over
  the first `j` vectors, and the sum over the floors from `j` on of the weighted squared
  correlations.
* `Gauge.weightedSquareProduct`: the product of the second moments `F.weightedSquareIntegral` of the
  two correlations, times a constant that depends on the gauge and on the head `p`.

## Main definitions and results

* `New.Floors.Gauge.sq_lintegral_le_mul_lintegral`,
  `New.Floors.Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section`: separating the frames, also
  with a pivot on a section.
* `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_char`: the gain from a frequency.
* `New.Floors.Gauge.partialCorrelation_mul_eq_integral_sectionPoint`,
  `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`: the phase of the lifts and the gain from
  two heads.
* `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_le_sum_deepModulus`: the cut at the first deep
  vector.
* `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep`,
  `New.Floors.Gauge.formMajorant_sq_le_of_hasDeepVector`,
  `New.Floors.Gauge.formMajorant_zero_sq_le_of_hasDeepVector`: the gains from a deep vector.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ComplexConjugate _root_.InnerProductSpace _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.RCLike _root_.Function.RCLike _root_.GRHReadable.New.Floors.Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {ξ : Aˣ} {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

variable {j p q W x}

/-- The phase of the lifts. Let the place datum `F` have a gauge, let `W` be a cut Bessel function,
`ξ = (1 / p_i - 1 / q_i) / F.levelUnit`, and let `n` lie in the Heisenberg group of floor `i`. Let
`y'` be the point over `n` of the section `⟨e_i, y'⟩ = star p_i`. The correlation from floor `i + 1`
on at `(n g, n g')` is the integral, over the next vector `y = σ⁻¹ e_(i+1)`, of `ψ(-ξ ⟨y', y⟩)`
times the correlation from floor `i + 2` on at `(σ g, σ g')`, which does not depend on `y'`. -/
lemma Gauge.partialCorrelation_mul_eq_integral_sectionPoint (Γ : Gauge F) (hk : F.IsCut W)
    {i : Fin 𝔰.ϱ} (hξ : ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) {n : T.G}
    (hn : n ∈ floorUnipotent i) (g g' : T.G) :
    F.partialCorrelation (i + 1) (frameCorrelation W (weylRatio (i + 1) p q)) (n * g) (n * g') =
      ∫ σ : T.G, ψ (-ξ.val * star (sectionPoint i (star (p i).val) n) ⬝ᵥ
          T.splitGram *ᵥ orbitPoint i.succ σ) *
        F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q)) (σ * g)
          (σ * g')
          ∂F.floorMeasure (i + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t : ({k : 𝔰.BesselIndex // i + 1 ≤ floorOf k} → A) × skewAdjoint A,
      n = P.heisenbergElem (T := T) i t := exists_eq_heisenbergElem_of_mem hn
  let ω : 𝔰.BesselIndex → A := inclMatrix A Subtype.val *ᵥ t.1
  obtain ⟨μ, hμ⟩ : ∃ μ : A, sectionPoint i (star (p i).val) (P.heisenbergElem (T := T) i t) =
      star (p i).val • (Pi.single (eStar i) 1 - ω + μ • Pi.single (Sum.inl i) 1) :=
    exists_sectionPoint_heisenbergElem_eq (star (p i).val) t
  have h_phase : F.partialCorrelation (i + 1) (frameCorrelation W (weylRatio (i + 1) p q))
      (P.heisenbergElem (T := T) i t * g) (P.heisenbergElem (T := T) i t * g') =
        ∫ σ : T.G, ψ (-(F.levelUnit⁻¹.val * ((p i / q i).val - 1)) *
            star ω ⬝ᵥ T.splitGram *ᵥ orbitPoint i.succ σ) *
          F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q)) (σ * g)
            (σ * g')
            ∂F.floorMeasure (i + 1) := by
    simpa [ω] using partialCorrelation_weylRatio_heisenbergElem i (ε := 1) le_rfl le_rfl
      (Γ.isPairingKernel_frameCorrelation hk (i + 1) p q) t g g'
  rw [h_phase]
  refine integral_congr_ae (ae_floorMeasure_mem.mono fun σ hσ ↦ ?_)
  -- The next vector `y` is orthogonal to `e_i` and `e*_i`, so `⟨y', y⟩ = -p_i ⟨ω, y⟩`.
  have h_orth (k : 𝔰.BesselIndex) (h_lt : floorOf k < i + 1) :
      star (Pi.single k (1 : A)) ⬝ᵥ T.splitGram *ᵥ orbitPoint i.succ σ =
        star (Pi.single k (1 : A)) ⬝ᵥ T.splitGram *ᵥ Pi.single (𝔰.besselFrame i.succ) 1 := by
    have h_fix : (σ.val : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ Pi.single k 1 =
        Pi.single k 1 := by
      ext l
      simpa [Pi.single_apply, Matrix.one_apply] using mem_floorGroup.1 hσ l k h_lt
    rw [← U.form_mulVec_mulVec σ, h_fix, orbitPoint_eq_iff.1 rfl]
  have h_floor : floorOf (𝔰.besselFrame i.succ) = i + 1 := floorOf_besselFrame
  have h_e : star (Pi.single (Sum.inl i) (1 : A)) ⬝ᵥ T.splitGram *ᵥ orbitPoint i.succ σ = 0 := by
    have h_ne : eStar i ≠ 𝔰.besselFrame i.succ := fun h ↦ by
      rw [← h] at h_floor
      exact i.val.succ_ne_self h_floor.symm
    rw [h_orth _ (by simp)]
    simp [h_ne]
  have h_dual : star (Pi.single (eStar i) (1 : A)) ⬝ᵥ T.splitGram *ᵥ orbitPoint i.succ σ = 0 := by
    have h_ne : Sum.inl i ≠ 𝔰.besselFrame i.succ := fun h ↦ by simp [← h] at h_floor
    rw [h_orth _ (by simp)]
    simp [h_ne]
  have h_form : star (sectionPoint i (star (p i).val) (P.heisenbergElem (T := T) i t)) ⬝ᵥ
        T.splitGram *ᵥ orbitPoint i.succ σ =
      -(p i).val * star ω ⬝ᵥ T.splitGram *ᵥ orbitPoint i.succ σ := by
    simp only [hμ, star_smul, star_add, star_sub, star_star, smul_dotProduct, add_dotProduct,
      sub_dotProduct, h_e, h_dual, smul_eq_mul]
    ring
  have h_freq : -(F.levelUnit⁻¹.val * ((p i / q i).val - 1)) = -ξ.val * -(p i).val := by
    rw [hξ, div_eq_mul_inv, Units.val_mul]
    linear_combination -F.levelUnit⁻¹.val * (p i).inv_mul
  simp only [h_form, h_freq, mul_assoc]

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealShells
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.Gauge end GRHReadable.New.Floors.Gauge
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.RealPlaceSizes end GRHReadable.New.Floors.RealPlaceSizes
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Shape end GRHReadable.New.Shape
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cut Bessel functions at ℂ: integration of the local estimates over shells

This file integrates pointwise local estimates for Bessel functions at the place ℂ over the group.
Every position lies in a dyadic shell, and the positions outside the position ball at a scale are
the remote positions. The place ℂ lies over a real place of the totally real subfield, and the
docstrings call it a real place. The results are the absolute convergence of the forms, an
integrated bound, and a bound for the form of each floor.

Throughout k = card κ and n = ϱ + 1 (`New.Shape.n`), as in the exponents.
`New.Floors.RealPlaceSizes.complexData` is the place datum at ℂ: box ‖x‖ ≤ ρ, Haar measure
`New.Floors.PlaceData.groupMeasure`. `New.Floors.RealPlaceSizes.gauge` measures sizes by powers of
L. A list p is a head of length j (`New.Floors.Size.IsHead`) if the inverses of p₀ ⋯ p_{l-1}, l ≤ j,
have modulus at most L. `New.Floors.PlaceData.floorForm` is the form of floor j.
`New.Floors.PlaceData.formIntegrandL1Norm` and `New.Floors.PlaceData.formMajorant` bound its
integrand at a position x. `New.Floors.Gauge.weightedSquareProduct` is the weighted product of norms
that their squares are compared to.

## Main definitions and results

* `New.Floors.IsCutBessel`: the cut, at size ρ, of a normalised Bessel function (`New.IsCutPair`) of
  irreducible type, with the numerical constraints.
* `New.Floors.IsCutBessel.lintegral_formMajorant_ne_top`: the forms converge absolutely.
* `New.Floors.IsCutBessel.norm_floorForm_le`: a local bound with gain (π / |y|) ^ (2 (k - 5)) gives
  a bound for the form.

Notions from other files:
* `New.Floors.complexPlace`: The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure
  under `r ↦ r i`, modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant
  `kernelBound = π ^ 2`.
* `New.IsCutPair`: Two Bessel functions, full and cut (`New.FullOrCut.select`), with base b and
  degree f. The cut one vanishes where `New.besselLength` exceeds b ^ (6 n + 2), n = ϱ + 1. Their L²
  distance is at most b ^ (-r³ f) √(card I), and f also sets their decay.
* `New.Floors.RealPlaceSizes`: The box radius is ρ = b ^ (6 n + 2) ≥ 8 r with b ≥ 2, the exponent
  s > 10⁹ n³ is fixed by k = s + 3 n + 6, and k ≥ n⁷, ϱ ≥ 10⁸.
* `New.headWeight`: The product of max(1, |δ|⁻¹) ^ K over the products δ = p₀ ⋯ p_l, l < j, if these
  have modulus at most R, and 0 otherwise. `New.dampedPower`: The gain r ^ K min(1, r)⁶.
* `weylElem j p`: The Weyl element w_p, with e_a ↦ p_a e*_a and e*_a ↦ e_a / p̄_a for a < j.
  `New.Floors.PlaceData.IsNear`: g is near at j if the coset `partialUnitriangularGroup j` · g meets
  the box. The frame is (e₀, …, e_{ϱ-1}, z), where e_a, e*_a are the hyperbolic pairs of basis
  vectors, and `New.Shape.top` is the position of z. `New.realFrameGram` x is the matrix of the
  products h(f_a, x f_b) of the frame vectors f_a; its entries are the frame entries of x.
* `New.Shape.scaledVolumeRatio`: The constant π ^ ((2ϱ + 1) k) · vol U(k) / vol U(r), where k = card
  κ and r is the rank of G₁. `New.Floors.PlaceData.headDensity`: A product of powers of |p_a q_a|,
  a < j. A normalised integral is an integral over G₁ times this density and
  `New.Floors.IsCutBessel.formConst`.
-/

noncomputable section

namespace New.Floors

section ComplexShells

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Floors.Size _root_.Fintype _root_.Real _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Shape _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Floors.Gauge _root_.GRHReadable.New.Floors.RealPlaceSizes

variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
  {F : C(𝔰.G₁, EuclideanSpace ℂ I)} {p q : ℕ → ℂˣ} {ρ L t b : ℝ}
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ} {F₀ : C(𝔰.G₁, EuclideanSpace ℂ I)}
  {f : ℕ}

/-! ### Cut Bessel functions and their gauges -/

namespace IsCutBessel

/-! ### Support of the forms -/

/-! ### Deep vectors and dyadic shells -/

/-! ### Summation over the shells -/

/-- Let `ρ`, `s`, `b` be the sizes of a cut Bessel function, `0 < r` and `1 ≤ L`, and let `H ≥ 0`
satisfy `L ^ n ^ 6 ≤ ρ ^ n ^ 6 * H`. At `t = max 1 (ρ ^ 24 * r)`, the bound for the sum over all
shells (`formConst_mul_lintegral_le`) is at most `scaledVolumeRatio * b ^ (2000 n ^ 9) * dampedPower
(k - n ^ 7) r⁻¹ * H`. -/
lemma shell_bound_le_dampedPower (hF : IsCutBessel F rep ρ s b F₀ f) {r H : ℝ} (r_pos : 0 < r)
    (one_le_L : 1 ≤ L) (H_nonneg : 0 ≤ H) (L_le : L ^ 𝔰.n ^ 6 ≤ ρ ^ 𝔰.n ^ 6 * H) :
    𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        max 1 (ρ ^ 24 * r) ^ (10 ^ 8 * 𝔰.n ^ 4) / max 1 (ρ ^ 24 * r) ^ s ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) r⁻¹ * H := by
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have one_le_b : 1 ≤ b := one_le_two.trans hF.two_le_b
  have const_pos : 0 < 𝔰.scaledVolumeRatio := by
    unfold scaledVolumeRatio volU
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 𝔰.k = 𝔰.n ^ 7 + K := exists_add_of_le hF.pow_seven_le_k
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 𝔰.ϱ = 10 ^ 8 + N := exists_add_of_le hF.ten_pow_le_varrho
  -- The exponent bounds use `10 ^ 8 ≤ 𝔰.ϱ` and `𝔰.n ^ 7 + K = 𝔰.k = s + 3 * 𝔰.n + 6`.
  have exp_L : 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 := by
    simp only [Shape.n, hN]
    lia
  have exp_t : 10 ^ 8 * 𝔰.n ^ 4 + (K + 6) ≤ s := by
    simp only [hF.k_eq, Shape.n, hN] at hK ⊢
    lia
  set t : ℝ := max 1 (ρ ^ 24 * r)
  have one_le_t : 1 ≤ t := le_max_left ..
  have mul_le_t : ρ ^ 24 * r ≤ t := le_max_right ..
  have const_le : ρ ^ 𝔰.n ^ 6 * ρ ^ (24 * 𝔰.n ^ 7) ≤ b ^ (2000 * 𝔰.n ^ 9) := by
    -- Both sides are powers of `b`, as `ρ = b ^ (6 * 𝔰.n + 2)`: compare exponents.
    simp only [hF.rho_eq, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_b (by lia)
  have div_le : ρ ^ 24 / t ≤ r⁻¹ := by
    rwa [div_le_iff₀ (by positivity), le_inv_mul_iff₀' r_pos]
  have inv_le : t⁻¹ ≤ min 1 r⁻¹ :=
    le_min (inv_le_one_of_one_le₀ one_le_t) (inv_anti₀ r_pos
      ((le_mul_of_one_le_left r_pos.le (one_le_pow₀ one_le_ρ)).trans mul_le_t))
  calc
    _ ≤ 𝔰.scaledVolumeRatio * (ρ ^ 𝔰.n ^ 6 * H) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ (10 ^ 8 * 𝔰.n ^ 4 + (K + 6)) := by
      grw [exp_L, L_le, ← exp_t]
    _ = 𝔰.scaledVolumeRatio * (ρ ^ 𝔰.n ^ 6 * ρ ^ (24 * 𝔰.n ^ 7)) *
        ((ρ ^ 24 / t) ^ K * t⁻¹ ^ 6) * H := by
      simp [hK, field, pow_add, div_pow, mul_add, pow_mul]
    _ ≤ 𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * (r⁻¹ ^ K * min 1 r⁻¹ ^ 6) * H := by
      grw [const_le, div_le, inv_le]
    _ = _ := by rw [dampedPower, hK, Nat.add_sub_cancel_left]

end IsCutBessel

end ComplexShells

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealBandLimits
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Gauge end GRHReadable.New.Floors.Gauge
namespace GRHReadable.New.Floors.IsCutBessel end GRHReadable.New.Floors.IsCutBessel
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The normalized cell integral Ξ and the local bounds at ℂ for cut Bessel functions

This file defines the normalized cell integral Ξ at the chart of the top floor, proves that it is
continuous, and gives the descent from each floor to the one below. It bounds the mass on the bottom
floor by the position ball and remote positions, and proves decay in the frequency and for unequal
last entries. At the end, a cut Bessel function `F` of a Bessel function `W` satisfies the local
bounds `New.HasLocalBounds` read by the sieve, given bounds on the matrix coefficient of `W` and on
volumes of balls. The place ℂ lies over a real place of the totally real subfield, and the
docstrings call it a real place.

`New.HasLocalBounds` asks for a system of forms `New.SieveSystem` on floors `0, …, ϱ + 1`, each
below the top an integral of the next one.

Throughout `F` is the cut of the Bessel function `W`, n = ϱ + 1, k = card κ and r is the rank of G₁.

## Main definitions and results

* `New.Floors.IsCutBessel.norm_floorForm_zero_le`: the mass at a real place, by the position ball
  and remote positions.
* `New.Floors.IsCutBessel.norm_floorForm_wave_le`, `New.Floors.IsCutBessel.norm_floorForm_heads_le`:
  decay in the frequency and for unequal last entries.
* `New.Floors.exists_hasLocalBounds_of_isCutBessel`: the local bounds.

Notions from other files:
* `New.Shape.G₁`: The unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on κ, and one vector z with h(z, z) = −1. `New.Shape.Form.besselU`: The
  unipotent group 𝖴 of block upper unitriangular elements with middle block 1.
  `New.besselQuotMeasure` computes integrals over 𝖴∖G₁. The frame is (e₀, …, e_{ϱ-1}, z), where e_a,
  e*_a are the hyperbolic pairs of basis vectors, and `New.Shape.top` is the position of z.
  `New.realFrameGram` x is the matrix of the products h(f_a, x f_b) of the frame vectors f_a; its
  entries are the frame entries of x.
* `weylElem j p`: The Weyl element w_p, with e_a ↦ p_a e*_a and e*_a ↦ e_a / p̄_a for a < j.
  `New.wave`: The character c ↦ exp (c - c̄) of ℂ. `New.unitOrOne`: c as a unit if c ≠ 0, and 1
  otherwise.
* `New.Shape.scaledVolumeRatio`: The constant π ^ ((2ϱ + 1) k) · vol U(k) / vol U(r), where k = card
  κ and r is the rank of G₁. `New.dampedPower`: The gain r ^ K min(1, r)⁶.
* `New.Floors.IsCutBessel` (in `New.Spanning.Frames.RealShells`): the cut, at size ρ, of a
  normalised Bessel function of irreducible type, with the numerical constraints.
* `New.Floors.IsCutBessel.formConst` (in `New.Spanning.Frames.RealShells`): the normalising constant
  vol U(k) / vol U(r) / (λ · card I)² of the forms.

## Relation to the literature

The estimates supply the local bounds of the Bessel systems built in
`New.Spanning.Bessel.FillingData`.
-/

noncomputable section

namespace New.Floors

/-!
## The normalized cell integral Ξ and the top floor
-/

section BandLimits

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Fintype _root_.GRHReadable.New.RealPlace _root_.Real _root_.ENNReal _root_.InnerProductSpace _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.IsCutBessel _root_.GRHReadable.Function _root_.Function _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.Gauge

variable {𝔰 : Shape} {s : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
  {ρ b : ℝ} {f : ℕ} {F W : C(𝔰.G₁, EuclideanSpace ℂ I)}

/-!
## The mass on the bottom floor, decay, and the local bounds
-/

/-- Let `F` be the cut of the Bessel function `W` with base `b` and degree `f`, so that their L²
distance is at most `b ^ (-r ^ 3 f) √(card I)`. Replacing `F` by `W` changes the matrix coefficient
`quotientPairing` by at most `2 b ^ (-r ^ 3 f) card I` at every position `x`. -/
lemma IsCutBessel.enorm_quotientPairing_sub_le (hF : IsCutBessel F rep ρ s b W f) (x : 𝔰.G₁) :
    ‖quotientPairing F F x - quotientPairing W W x‖ₑ ≤
      2 * (.ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f)) * card I) := by
  -- The difference is `⟪F - W, R(x) F⟫ + ⟪W, R(x) (F - W)⟫`.
  have hF_bes : IsBesselFunction rep F := hF.isBesselFunction .cut
  have hW_bes : IsBesselFunction rep W := hF.isBesselFunction .full
  have h_sub_bes : IsBesselFunction rep fun y ↦ F y - W y := isBesselFunction_sub hF_bes hW_bes
  set ε : ℝ≥0∞ := .ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f))
  have F_norm : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure ≤ card I := hF.lintegral_sq_cut_le
  have W_norm : ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure ≤ card I := hF.lintegral_sq_full_eq.le
  have sub_norm : ∫⁻ y, ‖F y - W y‖ₑ ^ 2 ∂besselQuotMeasure ≤ ε ^ 2 * card I :=
    hF.lintegral_sq_sub_le
  have integrable {B : C(𝔰.G₁, EuclideanSpace ℂ I)} (hB : IsBesselFunction rep B)
      (B_norm : ∫⁻ y, ‖B y‖ₑ ^ 2 ∂besselQuotMeasure ≤ card I) :
      Integrable (fun y ↦ ⟪B y, B (y * x)⟫_ℂ) besselQuotMeasure := by
    have L1_le : ∫⁻ y, ‖⟪B y, B (y * x)⟫_ℂ‖ₑ ∂besselQuotMeasure ≤ card I := by
      grw [← ENNReal.pow_le_pow_left_iff two_ne_zero,
        sq_lintegral_enorm_inner_le hB.stronglyMeasurable hB, B_norm, sq]
    exact ⟨by fun_prop, L1_le.trans_lt (natCast_lt_top (card I))⟩
  have first_le : ∫⁻ y, ‖⟪F y - W y, F (y * x)⟫_ℂ‖ₑ ∂besselQuotMeasure ≤ ε * card I := by
    grw [← ENNReal.pow_le_pow_left_iff two_ne_zero,
      sq_lintegral_enorm_inner_le h_sub_bes.stronglyMeasurable hF_bes, sub_norm, F_norm]
    exact le_of_eq (by ring)
  have second_le : ∫⁻ y, ‖⟪W y, F (y * x) - W (y * x)⟫_ℂ‖ₑ ∂besselQuotMeasure ≤ ε * card I := by
    grw [← ENNReal.pow_le_pow_left_iff two_ne_zero,
      sq_lintegral_enorm_inner_le hW_bes.stronglyMeasurable h_sub_bes, sub_norm, W_norm]
    exact le_of_eq (by ring)
  calc
    _ = ‖∫ y, ⟪F y - W y, F (y * x)⟫_ℂ + ⟪W y, F (y * x) - W (y * x)⟫_ℂ ∂besselQuotMeasure‖ₑ := by
      simp_rw [inner_sub_left, inner_sub_right, sub_add_sub_cancel]
      rw [integral_sub (integrable hF_bes F_norm) (integrable hW_bes W_norm), quotientPairing,
        quotientPairing]
    _ ≤ ∫⁻ y, ‖⟪F y - W y, F (y * x)⟫_ℂ‖ₑ + ‖⟪W y, F (y * x) - W (y * x)⟫_ℂ‖ₑ
        ∂besselQuotMeasure :=
      (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y ↦ enorm_add_le _ _)
    _ ≤ 2 * (ε * card I) := by grw [lintegral_add_left (by fun_prop), first_le, second_le, two_mul]

/-- The box radius `ρ = b ^ (6 n + 2)` of a cut Bessel function is at most `b ^ (7 n)`. -/
lemma IsCutBessel.rho_le_pow (hF : IsCutBessel F rep ρ s b W f) : ρ ≤ b ^ (7 * 𝔰.n) := by
  have two_le_n : 2 ≤ 𝔰.n := Nat.succ_le_succ (le_trans (by norm_num) hF.ten_pow_le_varrho)
  rw [hF.rho_eq]
  exact pow_le_pow_right₀ (one_le_two.trans hF.two_le_b) (by lia)

end BandLimits

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Terms
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Near terms in the filling theorem: frames, cell ranks, nearness and integrality

The terms `γ` of the count in the filling theorem are rational elements of the unitary group.
The data are `S : New.Filling E 𝔰` for a shape `𝔰`, with the size hypotheses
`New.Filling.IsAdmissible`, which compare all constants with powers of the large parameter `b`.
For the frame `(e₁, …, e_ϱ, z)`, `New.frameImage γ` is the matrix of its image under `γ`, and
`S.frameProducts γ` is the Gram matrix of the frame against its image, with leading minors
`New.leadingMinor`. This file describes how the flags of the frame and of its image under `γ` meet,
defines the cell rank and nearness of `γ`, proves a norm identity for `S.termDisc γ`, bounds the
Gram entries of near terms by powers of `S.b`, and shows that the Gram entries of terms are
algebraic integers.

## Main definitions and results

* `New.Filling.CharsAgree`, `New.PairOccursAt`, `New.Filling.HasCellRank`: the terms that respect
  the unipotent character, the vectors common to the two flags of a term, and its cell rank.
* `New.Filling.IsNear`: `γ` is near if some boxed point `y` (`New.Filling.boxedPoints`) has `γ⁻¹ y`
  boxed.
* `New.Filling.norm_sq_middle_part_eq`, `New.Filling.map_termDisc_eq_norm`: a norm identity, which
  makes `S.termDisc γ` real and nonnegative at every infinite place. So `S.termDisc γ` is totally
  positive or zero (`New.Filling.termDisc_pos_or_eq_zero`).
* `New.Filling.IsNear.norm_frameProducts_le`, `New.Filling.IsNear.norm_map_leadingMinor_sq_le`: for
  a near term, the Gram entries and the leading minors are bounded by powers of the size parameter
  `S.b`.

Notions from other files:
* `New.Filling.G`: for a commutative ring R with involution, the unitary group over R of ϱ
  hyperbolic pairs and the middle Gram matrix diag(1, …, 1, −N) on X₀ ⊕ Ez, in the basis e₁, …, e_ϱ;
  x_i (i in κ), z; e*₁, …, e*_ϱ.
* `New.Filling.termDisc`: 𝗀(γ) = |D_{ϱ+1}|² − N²|D_ϱ|², with D_l the leading minors of
  `New.Filling.frameProducts γ`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselU0`: the Bessel unipotent group 𝖴 of isometries
  that are block upper unitriangular and trivial on the middle block, and its elements that fix each
  vector of the frame.
* `New.Filling.mainSecondMoment`, `New.Filling.identitySecondMoment`: the numbers
  sourceDim² / (besselDegree · mass), with the mass of the genus of the standard lattice, and
  sourceDim times the order of the reduced image of the Bessel subgroup `besselS`.
-/

noncomputable section

namespace New.Filling

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Real _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.Complex _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {s s' : T.G}
  {E : Type} [Field E] [CMType E] {S : Filling E 𝔰} {γ u : S.G E} {c c' : S.Classes}
  {r : S.ResidueGL} {x y : Fin (𝔰.ϱ + 1) → E}

/-! ### Frames and the Bessel subgroup -/

/-- The frame columns of a product s s' are s times those of s'. -/
lemma frameImage_mul : frameImage (s * s').val.val = s.val.val * frameImage s'.val.val := rfl

/-- The isometry s⁻¹s' fixes the frame (e₁, …, e_ϱ, z) if and only if s and s' map the frame to
the same vectors. -/
lemma frameImage_inv_mul_eq_iff :
    frameImage (s⁻¹ * s').val.val = frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) ↔
      frameImage s.val.val = frameImage s'.val.val := by
  -- cancel the invertible matrix `s⁻¹` on the left
  refine Iff.trans ?_ s⁻¹.val.val.mul_right_inj_of_invertible
  rw [← frameImage_mul, ← frameImage_mul, inv_mul_cancel, eq_comm]
  rfl

/-! ### Vectors shared by two frames and the norm identity -/

/-- The middle form is anisotropic on the vectors without `z`-coordinate. -/
lemma eq_zero_of_ratMiddle_form_eq_zero (w : 𝔰.MiddleIndex → E) (hw : w (Sum.inr ()) = 0)
    (h_norm : star w ⬝ᵥ S.ratMiddle E *ᵥ w = 0) :
    w = 0 := by
  let v₀ : InfinitePlace E := Classical.ofNonempty
  -- at an infinite place the form is the sum of the squared absolute values on `X₀`
  have h_sum : ∑ i : 𝔰.κ, ‖Φ v₀ (w (Sum.inl i))‖ ^ 2 = 0 := by
    simpa [middleGram, hw, conj_mul', dotProduct, mulVec, Matrix.one_apply, ← ofReal_inj]
      using congrArg (Φ v₀) h_norm
  simpa [hw, funext_iff, sum_eq_zero_iff_of_nonneg] using h_sum

/-! ### Passing to the infinite and the finite places; the Bessel group; sizes of constants -/

/-- If γ is a term over (c, r, c'), then the matrix of h_c⁻¹ γ h_c' in the lattice basis is
integral over Ô E. -/
lemma termsOver.isIntMatrix_translateByClassReps :
    γ ∈ S.termsOver c r c' → IsIntMatrix (Ô E) (S.translateByClassReps c c' γ).val.val := by
  rintro ⟨g, -, hg⟩
  rw [← hg]
  exact g.2.isIntMatrix

/-- An isometry that fixes every vector of the frame (e₁, …, e_ϱ, z) lies in `besselS`. -/
lemma mem_besselS_of_frameImage_eq_one (h_fix : frameImage s.val.val = frameImage 1) :
    s ∈ besselS :=
  mem_besselS_iff_frameImage.2 fun i a _ ↦ congrFun₂ h_fix i a

end New.Filling

end
end GRHReadable
end


