-- Prove2me | Definitions.hex_33.hex_a3.Def_GRHReadableT076
-- name    : GRHReadableT076
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:22:59.581997+00:00
-- url     : https://prove2.me/theorems/33a3d38d-7323-544d-aef5-a1ec8d4092a1
-- title:
--   Definitions bundle GRHReadableT076 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 108 declarations of that development: 33 definitions, 4 inductive types or structures and 71 theorems. The definitions and types are `GRHReadable.New.AlgForm`, `GRHReadable.New.Grading`, `GRHReadable.New.Grading.besselGroup`, `GRHReadable.New.Grading.besselProj`, `GRHReadable.New.Grading.gradeOf`, `GRHReadable.New.Grading.inclX`, `GRHReadable.New.Grading.stringReversal`, `GRHReadable.New.Grading.unipotent`, `GRHReadable.New.HasDegreeGe`, `GRHReadable.New.Modulus`, `GRHReadable.New.Modulus.IsGenerator`, `GRHReadable.New.Modulus.ResidueRing`, `GRHReadable.New.Modulus.generator`, `GRHReadable.New.Modulus.liftFn`, `GRHReadable.New.Modulus.places`, `GRHReadable.New.Modulus.primAddChar`, `GRHReadable.New.Modulus.reduction`, `GRHReadable.New.SmoothForm`, `GRHReadable.New.Space.IsStd`, `GRHReadable.New.Space.Splitting.finFrameVector`, `GRHReadable.New.Space.Splitting.slice`, `GRHReadable.New.Space.Splitting.zeroTerm`, `GRHReadable.New.Space.formAdjoint`, `GRHReadable.New.Space.formTranslation`, `GRHReadable.New.Space.forms`, `GRHReadable.New.Space.hom`, `GRHReadable.New.Space.jetSeries`, `GRHReadable.New.Space.ratCoordMatrix`, `GRHReadable.New.Space.weightRep`, `GRHReadable.New.algFormCoeff`, `GRHReadable.New.conjWeylMatrix`, `GRHReadable.New.conjWeylRep`, `GRHReadable.New.detFin`, `GRHReadable.New.gradedBlocks`, `GRHReadable.New.gradedGram`, `GRHReadable.New.matrixToVec`, `GRHReadable.New.smoothFormRep`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`, `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`, `Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability`, `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`, `Lib.DiscreteSeries.Rigidity.KernelFixes`, `Lib.GLn.SchurModule.SchurOrthogonality`, `Lib.Weil.Construction.ThetaJets`, `Lib.Weil.DualPair.Defs`, `Lib.Weil.MixedModel.ThetaInvariance`, `Lib.Weil.MixedModel.ZeroTerm`, `Lib.Weil.Periods.Grading`.
--
--   **Imports.** It imports the bundles `GRHReadableT060` and `GRHReadableT061` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT091`, `GRHReadableT092`, `GRHReadableT093`, `GRHReadableT094`, `GRHReadableT095`, `GRHReadableT096`, `GRHReadableT097` and `GRHReadableT098`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_e6.hex_da.Def_GRHReadableT060
import Definitions.hex_b1.hex_73.Def_GRHReadableT061

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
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

variable [CompleteSpace X]

/-- Let `o` be injective, `w` dominant within the blocks of `ε` (`w j ≤ w i` whenever `ε i = ε j`
and `o i < o j`) and `P` a neighbourhood of `1`. Then each block diagonal `x` (commuting with
`diag ε`) near `1` has a circle factorisation (`New.IsCircleFactorization`), and its entire curve
`A` maps the closed unit disc into `P`. Such a factorisation is an entire curve `A` from `1` and a
fixed block diagonal `b`, triangular for `o`, with `diag (s ^ o) * x = A s * (diag (s ^ o) * b)` for
`|s| = 1`, where the diagonal of `b` gives `weightMinors w x`. -/
lemma eventually_exists_isCircleFactorization (ho : o.Injective) {w : n → ℤ}
    {P : Set (Matrix n n ℂ)} (hw : IsKDominant ε o w) (hP : P ∈ 𝓝 1) :
    ∀ᶠ x : Matrix n n ℂ in 𝓝 1, x ∈ blockDiagAlg ε →
      ∃ (A : ℂ → Matrix n n ℂ) (b : Matrix n n ℂ),
        IsCircleFactorization ε o w x A b ∧ ∀ s ∈ closedBall (0 : ℂ) 1, A s ∈ P := by
  -- Near `1` write `x = a b` with `a = 1 + lowerMask (ψ x)` lower unipotent; conjugation by
  -- `diag (s ^ o)` multiplies its entry `(i, j)` by `s ^ (o i - o j)`, a polynomial in `s`.
  have lower_mem (Z : Matrix n n ℂ) : 1 + lowerMask ε o Z ∈ blockDiagAlg ε :=
    add_mem (one_mem _) (mem_blockDiagAlg.2 fun i j h_sign ↦ by simp [h_sign])
  have lower_idem (Z : Matrix n n ℂ) : lowerMask ε o (lowerMask ε o Z) = lowerMask ε o Z :=
    Matrix.ext fun i j ↦ by simp +contextual
  obtain ⟨ψ, ⟨ψ_deriv, ψ_one⟩, chart⟩ := exists_borel_chart ε o ((lowerMask ε o).restrictScalars ℝ)
    (E := fun Z ↦ 1 + Z) (.const_add 1 (hasStrictFDerivAt_id 0)) (add_zero 1) lower_mem lower_idem
  let A (Z : Matrix n n ℂ) (s : ℂ) : Matrix n n ℂ :=
    1 + of fun i j ↦ s ^ (o i - o j).toNat * lowerMask ε o Z i j
  -- `A 0 s = 1`, so by compactness of the disc `A Z s ∈ P` holds on it for `Z` near `0 = ψ 1`.
  have A_one (s : ℂ) : A (ψ 1) s = 1 := by simp [A, ψ_one, ← ext_iff]
  have near : ∀ᶠ Z in 𝓝 (ψ 1), ∀ s ∈ closedBall (0 : ℂ) 1, A Z s ∈ P :=
    (isCompact_closedBall 0 1).eventually_forall_mem A P fun s _ ↦ by rwa [A_one]
  filter_upwards [chart, ψ_deriv.continuousAt near] with x hx_chart hx_near hx
  let a : Matrix n n ℂ := 1 + lowerMask ε o (ψ x)
  let b : Matrix n n ℂ := 1 + (1 - (lowerMask ε o).restrictScalars ℝ) (ψ x)
  obtain ⟨hb, ⟨ha_mem, hb_mem⟩, x_eq⟩ :
      IsBorelMatrix o b ∧ (a ∈ blockDiagAlg ε ∧ b ∈ blockDiagAlg ε) ∧ x = a * b := hx_chart hx
  have A_differentiable : Differentiable ℂ (A (ψ x)) :=
    differentiable_pi.2 fun i ↦ differentiable_pi.2 fun j ↦ by
      simp only [A, Matrix.add_apply, of_apply]
      fun_prop
  have det_b : b.det ≠ 0 := hb.2
  -- The lower unipotent factor `a` does not change `weightMinors w`.
  have minors_x : weightMinors w x = diagChar w b :=
    calc weightMinors w x = weightMinors w (a * b) := congrArg (weightMinors w) x_eq
      _ = diagChar w a * weightMinors w b :=
        hw.weightMinors_oppBorel_mul ho det_b ha_mem (isBorelMatrix_one_add_lowerMask ho _)
      _ = weightMinors w b := by simp [a, diagChar]
      _ = diagChar w b := by
        simpa using hw.weightMinors_mul_borel ho (x := 1) (by simp) hb_mem hb
  have on_circle (s : Circle) : diagonal (fun i : n ↦ (s : ℂ) ^ o i) * x =
      A (ψ x) s * (diagonal (fun i : n ↦ (s : ℂ) ^ o i) * b) :=
    calc _ = diagonal (fun i : n ↦ (s : ℂ) ^ o i) * a * b := by rw [mul_assoc, ← x_eq]
      _ = _ := by rw [diagonal_mul_one_add_lowerMask, mul_assoc]
  exact ⟨A (ψ x), b,
    { mem_blockDiagAlg := hb_mem
      isBorelMatrix := hb
      analyticAt := A_differentiable.analyticAt
      apply_zero := by simp +contextual [A, ← ext_iff]
      weightMinors_eq := minors_x
      diagonal_mul_eq := on_circle }, hx_near⟩

/-- The circle mean at a point with a circle factorisation, for injective `o`. Let `F'` extend `F`
to products `h * b` with factor `∏ τ, diagChar (u τ) (b τ)`, as in `New.IsHolOfWeight`, with blocks
given by `ε'`. Let each `g τ` be block diagonal with circle factorisation
`diag (s ^ o) * g τ = A τ s * (diag (s ^ o) * b τ)` (`New.IsCircleFactorization`), and let `F'` be
analytic along `A` over the closed unit disc. Then for `q` analytic on the disc the mean over
`|s| = 1` of `F (diag (s ^ o) * g) * ((∏ τ, ∏ i, (s ^ o i) ^ u τ i)⁻¹ * q s)` is
`q 0 * (∏ τ, weightMinors (u τ) (g τ)) * F 1`. -/
theorem circle_mean_of_isCircleFactorization (ho : o.Injective) {u : Φ → n → ℤ}
    {F : (Φ → USign ε) → ℂ} {F' : (Φ → Matrix n n ℂ) → ℂ}
    (hF' : ∀ (h : Φ → USign ε) (b : Φ → Matrix n n ℂ), (∀ τ : Φ, IsBorelMatrix o (b τ)) →
      (∀ τ : Φ, (h τ : Matrix n n ℂ) ∈ blockDiagAlg ε' ∧ b τ ∈ blockDiagAlg ε') →
      F' (fun τ : Φ ↦ h τ * b τ) = (∏ τ : Φ, diagChar (u τ) (b τ)) * F h)
    {g : Φ → USign ε} (hg : ∀ τ : Φ, (g τ : Matrix n n ℂ) ∈ blockDiagAlg ε')
    {A : Φ → ℂ → Matrix n n ℂ} {b : Φ → Matrix n n ℂ}
    (h_factor : ∀ τ : Φ, IsCircleFactorization ε' o (u τ) (g τ) (A τ) (b τ))
    (hA : ∀ s ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ F' fun τ : Φ ↦ A τ s)
    {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) :
    ∫ θ : UnitAddCircle,
        F (fun τ : Φ ↦ diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
          ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle) =
      q 0 * (∏ τ : Φ, weightMinors (u τ) (g τ)) * F 1 := by
  have b_tri (τ : Φ) : IsBorelMatrix o (b τ) := (h_factor τ).isBorelMatrix
  let β : ℂ := ∏ τ : Φ, ∏ i : n, b τ i i ^ u τ i
  have β_ne : β ≠ 0 := by simp [β, (b_tri _).diag_ne_zero ho, prod_eq_zero_iff, zpow_ne_zero]
  -- With `d = diag (s ^ o)` we have `A s = (d g) (d b)⁻¹`, and `d b` is triangular.
  have on_circle (s : Circle) : F' (fun τ ↦ A τ s) = β⁻¹ * (∏ τ, ∏ i, ((s : ℂ) ^ o i) ^ u τ i)⁻¹ *
      F fun τ ↦ diagTorus ε (fun i ↦ s ^ o i) * g τ := by
    let dg (τ : Φ) : USign ε := diagTorus ε (fun i ↦ s ^ o i) * g τ
    let db (τ : Φ) : Matrix n n ℂ := diagonal (fun i ↦ (s : ℂ) ^ o i) * b τ
    have db_tri (τ : Φ) : IsBorelMatrix o (db τ) := (isBorelMatrix_diagonal s).mul (b_tri τ)
    have blocks (τ : Φ) : ↑(dg τ) ∈ blockDiagAlg ε' ∧ (db τ)⁻¹ ∈ blockDiagAlg ε' := by
      simp [dg, db, hg, (h_factor τ).mem_blockDiagAlg, Matrix.mul_inv_rev, diagTorus,
        diagonal_mem_blockDiagAlg, mul_mem]
    have A_eq (τ : Φ) : dg τ * (db τ)⁻¹ = A τ s := by
      have dg_eq : dg τ = A τ s * db τ := by
        simpa [dg, db, diagTorus] using (h_factor τ).diagonal_mul_eq s
      simp [dg_eq, (db_tri τ).2]
    have char_inv (τ : Φ) : diagChar (u τ) (db τ)⁻¹ =
        (∏ i, b τ i i ^ u τ i)⁻¹ * (∏ i, ((s : ℂ) ^ o i) ^ u τ i)⁻¹ := by
      simp [diagChar, (db_tri τ).inv_apply_diag ho, db, mul_zpow, prod_mul_distrib]
    simpa only [A_eq, char_inv, prod_mul_distrib, prod_inv_distrib] using
      hF' dg (fun τ ↦ (db τ)⁻¹) (fun τ ↦ (db_tri τ).inv) blocks
  have at_centre : F' (fun τ ↦ A τ 0) = F 1 := by
    simpa [(h_factor _).apply_zero, IsBorelMatrix, blockTriangular_one, diagChar] using hF' 1 1
  have holomorphic : AnalyticOnNhd ℂ (fun s ↦ q s * β * F' fun τ ↦ A τ s) (closedBall 0 1) :=
    (hq.mul analyticOnNhd_const).mul fun s hs ↦
      .comp (hA s hs) (.pi fun τ ↦ (h_factor τ).analyticAt s)
  calc _ = ∫ θ : UnitAddCircle, q θ.toCircle * β * F' fun τ ↦ A τ θ.toCircle := by
        congr with θ
        rw [on_circle]
        field_simp
    _ = q 0 * β * F' fun τ ↦ A τ 0 := integral_comp_toCircle_eq_apply_zero
      holomorphic.differentiableOn
    _ = _ := by simp [β, at_centre, (h_factor _).weightMinors_eq, diagChar]

/-- The mean over the circle `diag (s ^ o)` of a function of weight `u`. Let `o` be injective and
`ε'` be `1` or `ε`, and let `F` on `(USign ε)^Φ`, the tuples in the unitary group of `diag ε`, be
holomorphic of weight `u` for `o` and `ε'` (`IsHolOfWeight`), with each `u τ` `K`-dominant:
`u τ j ≤ u τ i` whenever `ε' i = ε' j` and `o i < o j`. Let each `g τ` commute with `diag ε'` and
let `q` be analytic on a neighbourhood of the closed unit disc. Then the mean over `|s| = 1` of
`F (diag (s ^ o) * g) * ((∏ τ, ∏ i, (s ^ o i) ^ u τ i)⁻¹ * q s)` is
`q 0 * (∏ τ, weightMinors (u τ) (g τ)) * F 1`, where `weightMinors l g` is the product over all
integers `t` of the principal minor of `g` on `{i | t ≤ l i}`, divided by `det g` when `t ≤ 0`. -/
theorem IsHolOfWeight.circle_mean_weightMinors (ho : o.Injective) {u : Φ → n → ℤ}
    {F : (Φ → USign ε) → ℂ} {g : Φ → USign ε} (hF : IsHolOfWeight ε o u F ε')
    (hε : ε' = 1 ∨ ε' = ε) (hu : ∀ τ : Φ, IsKDominant ε' o (u τ))
    (hg : ∀ τ : Φ, (g τ : Matrix n n ℂ) ∈ blockDiagAlg ε')
    (q : ℂ → ℂ) (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) :
    ∫ θ : UnitAddCircle,
        F (fun τ : Φ ↦ diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
          ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle) =
      q 0 * (∏ τ : Φ, weightMinors (u τ) (g τ)) * F 1 := by
  -- Join `1` to `g` by analytic paths `c τ`. Both sides are analytic along them, and near `1` the
  -- formula is the mean value property along the curve of a circle factorisation.
  choose c c_zero c_one c_analytic c_mem using fun τ : Φ ↦ exists_analytic_path hε (g τ) (hg τ)
  obtain ⟨F', hF'⟩ := hF
  let d (s : Circle) : Matrix n n ℂ := diagonal fun i ↦ (s : ℂ) ^ o i
  have on_path (s : Circle) (t : ℝ) : AnalyticAt ℂ F' (fun τ ↦ d s * c τ t) ∧
      F' (fun τ ↦ d s * c τ t) = F fun τ ↦ diagTorus ε (fun i ↦ s ^ o i) * c τ t := by
    simpa [d, c_mem, diagTorus, IsBorelMatrix, blockTriangular_one, diagonal_mem_blockDiagAlg,
      mul_mem, diagChar] using hF' (fun τ ↦ diagTorus ε (fun i ↦ s ^ o i) * c τ t) 1
  let weight (s : ℂ) : ℂ := (∏ τ, ∏ i, (s ^ o i) ^ u τ i)⁻¹ * q s
  let lhs (t : ℝ) : ℂ :=
    ∫ θ : UnitAddCircle, F' (fun τ ↦ d θ.toCircle * c τ t) * weight θ.toCircle
  let rhs (t : ℝ) : ℂ := q 0 * (∏ τ, weightMinors (u τ) (c τ t)) * F 1
  suffices h_path : lhs = rhs by
    simpa only [lhs, rhs, weight, on_path, c_one] using congrFun h_path 1
  have lhs_analytic : AnalyticOnNhd ℝ lhs .univ := fun t _ ↦ by
    -- the integrand is analytic in the point, uniformly in `θ`, which enters through `ι θ`
    let ι (θ : UnitAddCircle) : (Φ → Matrix n n ℂ) × ℂ := (fun _ ↦ d θ.toCircle, weight θ.toCircle)
    have q_analytic (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : AnalyticAt ℂ q z := hq z hz
    have hι : Continuous ι := continuous_iff_continuousAt.2 <| by
      fun_prop (disch := simp [zpow_ne_zero, prod_eq_zero_iff, norm_coe])
    have F'_analytic (s : Circle) : AnalyticAt ℂ F' (fun τ ↦ d s * c τ t) := (on_path s t).1
    exact ((IsAnalyticFamily.of_analyticAt hι (fun (a, b, w) ↦ F' (b * a) * w) (by fun_prop)
      ).analyticAt_integral volume).restrictScalars.comp_of_eq (.pi fun τ ↦ c_analytic τ t) rfl
  have rhs_analytic : AnalyticOnNhd ℝ rhs .univ := fun t _ ↦ by
    have minors_analytic (τ : Φ) : AnalyticAt ℝ (fun t : ℝ ↦ weightMinors (u τ) (c τ t)) t :=
      (analyticAt_weightMinors (by simp [GeneralLinearGroup.det_ne_zero])).restrictScalars.comp
        (c_analytic τ t)
    fun_prop
  refine lhs_analytic.eq_of_eventuallyEq rhs_analytic (z₀ := 0) ?_
  -- `F'` is analytic on a box `V` around `1`, which contains `A s` for `|s| ≤ 1` and small `t`.
  have at_one : AnalyticAt ℂ F' fun _ ↦ 1 := by
    simpa using (hF' 1 1 (by simp [IsBorelMatrix, blockTriangular_one]) (by simp)).left
  obtain ⟨T, V, hV, V_analytic⟩ : ∃ (T : Finset Φ) (V : Φ → Set (Matrix n n ℂ)),
      (∀ τ, V τ ∈ 𝓝 1) ∧ Set.pi T V ⊆ {z | AnalyticAt ℂ F' z} :=
    mem_pi'.1 (nhds_pi.ge at_one.eventually_analyticAt)
  have factor_near (τ : Φ) : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (A : ℂ → Matrix n n ℂ) (b : Matrix n n ℂ),
      IsCircleFactorization ε' o (u τ) (c τ t) A b ∧ ∀ s ∈ closedBall (0 : ℂ) 1, A s ∈ V τ := by
    have c_tendsto : Tendsto (fun t ↦ (c τ t : Matrix n n ℂ)) (𝓝 0) (𝓝 1) :=
      (c_analytic τ 0).continuousAt.tendsto.mono_right (by simp [c_zero])
    filter_upwards [c_tendsto.eventually (eventually_exists_isCircleFactorization ho (hu τ) (hV τ))]
      with t ht using ht (c_mem τ t)
  filter_upwards [eventually_all.2 factor_near] with t ht
  choose A b factor A_mem using ht
  simpa only [lhs, rhs, weight, on_path] using circle_mean_of_isCircleFactorization ho
    (fun h b hb h_mem ↦ (hF' h b hb h_mem).2) (fun τ ↦ c_mem τ t) factor
    (fun s hs ↦ V_analytic fun τ _ ↦ A_mem τ s hs) hq

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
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

/-- An integer vector `o` that strictly reverses the order of a parameter `l` with a gap is
injective, and `o i < o j` holds only if `l j < l i`. -/
theorem New.injective_and_lt_of_reverses_order (hg : l.HasGap h) {o : n → ℤ}
    (ho : ∀ i j : n, l j < l i → o i < o j) :
    o.Injective ∧ ∀ i j : n, o i < o j → l j < l i := by
  have h_order (i j : n) (hij : o i < o j) : l j < l i := by
    by_contra! h_le
    rcases h_le.lt_or_eq with h_lt | h_eq
    exacts [(ho j i h_lt).not_gt hij, hij.ne (congrArg o (hg.injective h_eq))]
  refine ⟨fun i j hij ↦ hg.injective ?_, h_order⟩
  exact le_antisymm (not_lt.1 fun h_lt ↦ (ho i j h_lt).ne hij)
    (not_lt.1 fun h_lt ↦ (ho j i h_lt).ne' hij)

variable [DecidableEq n]

/-- For θ in ℝ/ℤ let s = `θ.toCircle` and t = diag(s ^ o) in K. Let ν be K-dominant for injective
`o`, μ dominant for `-o`, let `y` factor as t⁻¹ y = A(s) t⁻¹ C with `A` entire, `A 0 = 1`, `C`
triangular (`IsCircleFactorization`), with `w * A s` accretive (Hermitian part positive definite) on
the unit disc (w is a matrix), let N = o · (ν − Λ) be a natural number that vanishes only for ν = Λ.
Then the mean over θ of m_ν(k t j⁻¹) · u · conj(m_Λ(k t)) / m_μ(w t* y t) is u conj(m_Λ(j)) / m_μ(w)
times
|m_Λ(k)|² / m_μ(y) if ν = Λ, and 0 otherwise. Here m_ν = `weightMinors ν` for each weight, and
dominance for the signs `1` compares all pairs of indices. -/
theorem New.integral_circle_weightMinors_div {o ν Λ μ : n → ℤ} {N : ℕ} (ho : o.Injective)
    (hν : IsKDominant ε o ν) (hμ : IsKDominant 1 (-o) μ) (hN : (N : ℤ) = o ⬝ᵥ (ν - Λ))
    (hN_zero : N = 0 ↔ ν = Λ) (j k : maxCompactU ε) (u : ℂ) {w y C : Matrix n n ℂ}
    {A : ℂ → Matrix n n ℂ} (hy : IsCircleFactorization 1 (-o) μ y A C)
    (hA_acc : ∀ s : ℂ, ‖s‖ ≤ 1 → (w * A s).IsAccretive) :
    ∫ θ : UnitAddCircle,
        (let t : maxCompactU ε := diagTorusK fun i : n ↦ θ.toCircle ^ o i
        weightMinors ν (k * t * j⁻¹).val * (u * conj (weightMinors Λ (k * t).val) /
          weightMinors μ (w * ((t : Matrix n n ℂ)ᴴ * y * t)))) =
      u * conj (weightMinors Λ j) / weightMinors μ w *
        (weightMinors Λ k * conj (weightMinors Λ k) / weightMinors μ y) *
          if ν = Λ then 1 else 0 := by
  -- On the circle the integrand is `m_ν(k t_s j⁻¹) / s ^ (o · ν)` times `q s`, with `q` analytic
  -- on the disc, so the mean is `q 0 * m_ν(j⁻¹) * m_ν(k)`.
  have hA := hy.analyticAt
  let T (s : Circle) : Matrix n n ℂ := diagonal fun i ↦ (s : ℂ) ^ o i
  let q (s : ℂ) : ℂ :=
    s ^ N * (u * conj (weightMinors Λ k) / weightMinors μ (w * A s)) / diagChar μ C
  have hq : AnalyticOnNhd ℂ q (Metric.closedBall 0 1) := fun s hs ↦ by
    have := hA_acc s (by simpa using hs)
    fun_prop (disch := simp [*, -det_mul, IsAccretive.det_ne_zero])
  have h_hol : IsHolOfWeight ε o (fun _ : Unit ↦ ν) (fun g ↦ ∏ τ, weightMinors ν (k * g τ)) ε :=
    isHolOfWeight_weightMinors ho k (fun _ ↦ hν) (GeneralLinearGroup.det_ne_zero _)
  have h_circle : ∫ θ : UnitAddCircle,
      weightMinors ν ((k : Matrix n n ℂ) * (T θ.toCircle * (j : Matrix n n ℂ)⁻¹)) *
        (((θ.toCircle : ℂ) ^ (o ⬝ᵥ ν))⁻¹ * q θ.toCircle) =
      q 0 * weightMinors ν (j : Matrix n n ℂ)⁻¹ * weightMinors ν k := by
    simpa [T, diagTorus, dotProduct, ← _root_.zpow_mul, ← zpow_sum_of_ne_zero] using
      h_hol.circle_mean_weightMinors ho (.inr rfl) (fun _ ↦ hν)
        (fun _ ↦ mem_maxCompactU.1 j⁻¹.property) q hq
  -- `h_circle` evaluates the mean; it remains to match its two sides with those of the goal.
  refine .trans ?_ (h_circle.trans ?_)
  · -- The triangular factor `t_s⁻¹ C t_s` comes out of the denominator as `diagChar`.
    congr with θ
    set s : Circle := θ.toCircle
    let t : Matrix n n ℂ := T s
    let t' : Matrix n n ℂ := T s⁻¹
    have h_factor : t' * y = A s * (t' * C) := by simpa [t', T] using hy.diagonal_mul_eq s
    have h_diag : diagChar μ (t' * C * t) = diagChar μ C := by
      simp [t, t', T, diagChar, zpow_ne_zero, mul_comm]
    have h_denom : weightMinors μ (w * (t' * y * t)) =
        weightMinors μ (w * A s) * diagChar μ C := by
      rw [h_factor, mul_assoc (A s), ← mul_assoc w, ← h_diag]
      simpa [t, t', T] using hμ.weightMinors_mul_borel (neg_injective.comp ho)
        (hA_acc s s.norm_coe.le).det_ne_zero (by simp)
        (((isBorelMatrix_diagonal s).mul hy.isBorelMatrix).mul (isBorelMatrix_diagonal s⁻¹))
    have h_num : conj (weightMinors Λ ((k : Matrix n n ℂ) * t)) =
        conj (weightMinors Λ k) / (s : ℂ) ^ (o ⬝ᵥ Λ) := by
      simp [t, T, conj_weightMinors, dotProduct, ← _root_.zpow_mul, ← zpow_sum_of_ne_zero,
        ← s.coe_inv_eq_conj, Pi.star_def, GeneralLinearGroup.det_ne_zero, zpow_ne_zero,
        div_eq_mul_inv, mul_comm]
    have h_integrand : u * conj (weightMinors Λ ((k : Matrix n n ℂ) * t)) /
        weightMinors μ (w * (t' * y * t)) = ((s : ℂ) ^ (o ⬝ᵥ ν))⁻¹ * q s := by
      have h_power : (s : ℂ) ^ N = (s : ℂ) ^ (o ⬝ᵥ ν) / (s : ℂ) ^ (o ⬝ᵥ Λ) := by
        rw [← zpow_natCast, hN, dotProduct_sub, zpow_sub₀ s.coe_ne_zero]
      simp only [q, h_num, h_denom, h_power]
      field_simp [zpow_ne_zero, s.coe_ne_zero]
    rw [← h_integrand]
    simp [t, t', T, diagTorus, Pi.star_def, ← s.coe_inv_eq_conj, mul_assoc]
  · -- At `s = 0`, `A 0 = 1`; either `ν = Λ` or both sides vanish.
    by_cases h_eq : ν = Λ
    · simp [q, hN_zero.2 h_eq, h_eq, hy.apply_zero, hy.weightMinors_eq, weightMinors_unitary_inv]
      ring
    · simp [q, mt hN_zero.1 h_eq, h_eq]

/-- For `-o` injective, μ dominant for `-o` and `x` in U(diag ε), every `b` near 1 has, for all `k`
in K, the following properties, where a_x = `blockDiagPart ε x` (the entries of x with ε_i = ε_j,
the others replaced by 0) and y = k* b k. The matrix y and its products with each j* a_x⁻¹ x j, j in
K, are accretive (Hermitian part positive definite), and y has a circle factorisation
(`New.IsCircleFactorization`) t⁻¹ y = A(s) t⁻¹ C for |s| = 1, t = diag(s ^ o), A entire, A 0 = 1, C
triangular, such that every product j* a_x⁻¹ x j * A(s),
|s| ≤ 1, is accretive. -/
theorem New.eventually_forall_accretive_circleFactorization {o μ : n → ℤ}
    (ho : (-o).Injective) (hμ : IsKDominant 1 (-o) μ) (x : USign ε) :
    let S (y : Matrix n n ℂ) (k : maxCompactU ε) : Matrix n n ℂ := (k : Matrix n n ℂ)ᴴ * y * k
    ∀ᶠ b : USign ε in nhds 1, ∀ k : maxCompactU ε,
      (∀ j : maxCompactU ε, (S ((blockDiagPart ε x)⁻¹ * x) j * S b k).IsAccretive) ∧
      (S b k).IsAccretive ∧
      ∃ (A : ℂ → Matrix n n ℂ) (C : Matrix n n ℂ),
        IsCircleFactorization 1 (-o) μ (S b k) A C ∧
          ∀ s : ℂ, ‖s‖ ≤ 1 → ∀ j : maxCompactU ε,
            (S ((blockDiagPart ε x)⁻¹ * x) j * A s).IsAccretive := by
  intro S
  -- By compactness of `K`, what holds near `1` holds at every `k* b k` for `b` near `1`.
  have h_transfer {P : Matrix n n ℂ → Prop} (hP : ∀ᶠ y : Matrix n n ℂ in nhds 1, P y) :
      ∀ᶠ b : USign ε in nhds 1, ∀ k : maxCompactU ε, P (S b k) := by
    simpa using ((show Continuous fun b : USign ε ↦ (b : Matrix n n ℂ) by fun_prop).tendsto' 1 1
      rfl).eventually <| isCompact_univ.eventually_forall_mem
        S {z | P z} fun k _ ↦ hP.filter_mono (by simp [S, ← maxCompactU.coe_inv])
  have h_acc_near : ∀ᶠ y : Matrix n n ℂ in nhds 1, ∀ j ∈ Set.univ,
      S ((blockDiagPart ε x)⁻¹ * x) j * y ∈ {z : Matrix n n ℂ | z.IsAccretive} :=
    isCompact_univ.eventually_forall_mem _ _ (by
      simp [S, IsAccretive.setOf_mem_nhds, GeneralLinearGroup.det_ne_zero])
  filter_upwards [h_transfer h_acc_near, h_transfer PosDef.one.isAccretive.setOf_mem_nhds,
    h_transfer (eventually_exists_isCircleFactorization ho hμ h_acc_near)] with b hb_acc hb
      hb_factor
  intro k
  obtain ⟨A, C, hAC, hA_acc⟩ := hb_factor k (by simp)
  exact ⟨fun j ↦ hb_acc k j trivial, hb k, A, C, hAC,
    fun s hs j ↦ hA_acc s (by simpa using hs) j trivial⟩

omit [DecidableEq n] in
/-- If ν is `K`-dominant for `-l` and is Λ or has ν − Λ outside `l.rootCone`, there is an injective
`o`, with ν `K`-dominant for `o` and −λ − ρ = `-paramAddRho l` dominant for `-o`, such that
N = o · (ν − Λ) is a natural number that vanishes only for ν = Λ. -/
theorem New.exists_order_isKDominant_dotProduct_eq_natCast (hg : l.HasGap h) {ν : n → ℤ}
    (hν : IsKDominant ε (-l) ν) (h_cone : ν ≠ l.lowestKType → ν - l.lowestKType ∉ l.rootCone) :
    ∃ (o : n → ℤ) (N : ℕ), o.Injective ∧ IsKDominant ε o ν ∧
      IsKDominant 1 (-o) (-paramAddRho l) ∧ (N : ℤ) = o ⬝ᵥ (ν - l.lowestKType) ∧
      (N = 0 ↔ ν = l.lowestKType) := by
  obtain ⟨o, N, ho, hN, hN_zero⟩ :=
    exists_order_dotProduct_eq_natCast fun h_ne ↦ h_cone (sub_ne_zero.1 h_ne)
  obtain ⟨ho_inj, h_order⟩ := injective_and_lt_of_reverses_order hg ho
  -- `o` orders the indices as `-l` does, so dominance carries over.
  have hν_dom : IsKDominant ε o ν := fun i j h_sign hij ↦
    hν i j h_sign (neg_lt_neg (h_order i j hij))
  have hμ_dom : IsKDominant 1 (-o) (-paramAddRho l) := fun i j h_sign hij ↦
    hg.isKDominant_neg_paramAddRho i j h_sign (h_order j i (neg_lt_neg_iff.1 hij))
  exact ⟨o, N, ho_inj, hν_dom, hμ_dom, hN, by simpa [sub_eq_zero] using hN_zero⟩

/-- The projection formula for `b` near `1`. Let `l = 2λ` have a gap and ν be a weight, `K`-dominant
for the order `-l`, that is the lowest `K`-type Λ or has ν − Λ outside `l.rootCone`. Then
∫_K conj(m_ν(k)) c_λ(x k b) dk is ∫_K |m_Λ|² · c_λ(x) c_λ(b) if ν = Λ, and `0` otherwise, where
c_λ = `l.dsCoeff` and m_w = `weightMinors w`. -/
theorem New.eventually_integral_conj_weightMinors_mul_dsCoeff (hg : l.HasGap h)
    (x : USign ε) {ν : n → ℤ} (hν : IsKDominant ε (-l) ν)
    (h_cone : ν ≠ l.lowestKType → ν - l.lowestKType ∉ l.rootCone) :
    ∀ᶠ b : USign ε in nhds 1,
      ∫ k : maxCompactU ε, conj (weightMinors ν k) * l.dsCoeff ↑(x * k * b) ∂haarK ε =
        l.lowestKType.kTypeNormSq * (l.dsCoeff x * l.dsCoeff b) *
          if ν = l.lowestKType then 1 else 0 := by
  -- The left side is a double integral over `K × K`, and averaging over a circle in `K` splits it.
  -- The circle is `diag (s ^ o)` for an order `o` such that `N = o · (ν - Λ)` is a natural number
  -- that vanishes only for `ν = Λ`.
  obtain ⟨o, N, ho_inj, hν_dom, hμ_dom, hN, hN_zero⟩ :=
    exists_order_isKDominant_dotProduct_eq_natCast hg hν h_cone
  let S (y : Matrix n n ℂ) (k : maxCompactU ε) : Matrix n n ℂ := (k : Matrix n n ℂ)ᴴ * y * k
  -- For `b` near 1, uniformly in `k`, `y = k* b k` satisfies `t_s⁻¹ y = A k s * t_s⁻¹ * C k` for
  -- `|s| = 1`, `t_s = diag (s ^ o)`, with `A k` entire, `A k 0 = 1` and `C k` triangular.
  filter_upwards [eventually_forall_accretive_circleFactorization (neg_injective.comp ho_inj)
    hμ_dom x] with b hb
  choose h_acc hb_acc A C h_factor hA_acc using hb
  -- With `j = a * k`, `H j k` is `conj (weightMinors ν a)` times the integrand at `k` of
  -- Flensted-Jensen's integral for `l.dsCoeff (x * a * b)`.
  let G (j k : maxCompactU ε) (y : Matrix n n ℂ) : ℂ :=
    weightMinors l.lowestKType (blockDiagPart ε x * j) * conj (weightMinors l.lowestKType k) /
      weightMinors (-paramAddRho l) (S ((blockDiagPart ε x)⁻¹ * x) j * y)
  let H (j k : maxCompactU ε) : ℂ := weightMinors ν (k * j⁻¹).val * G j k (S b k)
  have hH_int : Integrable H.uncurry ((haarK ε).prod (haarK ε)) := integrable_of_compactSpace <| by
    unfold H G S
    fun_prop (disch := simp [h_acc, GeneralLinearGroup.det_ne_zero])
  let F (k : maxCompactU ε) : ℂ := weightMinors l.lowestKType k *
    conj (weightMinors l.lowestKType k) / weightMinors (-paramAddRho l) (S b k)
  -- The mean of `H j (k t_s)` over the circle.
  let τ (θ : UnitAddCircle) : maxCompactU ε := diagTorusK fun i ↦ θ.toCircle ^ o i
  have h_mean (j k : maxCompactU ε) :
      ∫ θ, H j (k * τ θ) = G j j 1 * F k * if ν = l.lowestKType then 1 else 0 := by
    simpa [H, G, F, S, τ, mul_assoc] using integral_circle_weightMinors_div ho_inj hν_dom hμ_dom hN
      hN_zero j k (weightMinors l.lowestKType (blockDiagPart ε x * j)) (h_factor k)
      fun s hs ↦ hA_acc k s hs j
  let c : ℂ := l.lowestKType.kTypeNormSq
  have h_x : l.dsCoeff x = (∫ j, G j j 1 ∂haarK ε) / c := by
    simp [HCParam.dsCoeff, HCParam.flenstedJensen, G, S, c, mul_assoc]
  have h_b : l.dsCoeff b = (∫ k, F k ∂haarK ε) / c := by
    simp [dsCoeff_eq_flenstedJensen hg (one_mem _) (by simpa using hb_acc 1),
      HCParam.flenstedJensen, F, S, c]
  -- Use `dsCoeff_eq_flenstedJensen` for `x * a * b` with the factor `blockDiagPart ε x * a`.
  have h_left (a : maxCompactU ε) : conj (weightMinors ν a) * l.dsCoeff ↑(x * a * b) * c =
      ∫ k, H (a * k) k ∂haarK ε := by
    rw [dsCoeff_eq_flenstedJensen hg
      (mul_mem (blockDiagPart_mem x) (mem_maxCompactU.1 a.property)), HCParam.flenstedJensen]
    · simp [H, G, S, c, mul_assoc, ← maxCompactU.coe_inv, Matrix.mul_inv_rev, ne_of_gt,
        weightMinors_unitary_inv, integral_const_mul]
    · simpa [mul_assoc, ← maxCompactU.coe_inv, Matrix.mul_inv_rev] using h_acc 1 a
  -- After averaging over right multiplication by `(1, τ θ)` on `K × K`, the integrand is a function
  -- of `j` times a function of `k`.
  have h_average : ∫ p, H.uncurry p ∂(haarK ε).prod (haarK ε) =
      ∫ p, G p.1 p.1 1 * F p.2 * (if ν = l.lowestKType then 1 else 0) ∂(haarK ε).prod (haarK ε) :=
    integral_eq_of_circle_mean (T := fun θ p ↦ p * (1, τ θ)) (Continuous.measurable (by fun_prop))
      (fun θ ↦ measurePreserving_mul_right _ (1, τ θ))
      hH_int fun (j, k) ↦ by simpa using h_mean j k
  have hc : c ≠ 0 := by simp [c, ne_of_gt]
  apply mul_right_cancel₀ hc
  calc (∫ a : maxCompactU ε, conj (weightMinors ν a) * l.dsCoeff ↑(x * a * b) ∂haarK ε) * c
    _ = ∫ a, ∫ k, H (a * k) k ∂haarK ε ∂haarK ε := by simp_rw [← integral_mul_const, h_left]
    _ = ∫ p, H.uncurry p ∂(haarK ε).prod (haarK ε) :=
      ((measurePreserving_mul_prod ..).fubini hH_int).2
    _ = (∫ j, G j j 1 ∂haarK ε) * (∫ k, F k ∂haarK ε) * (if ν = l.lowestKType then 1 else 0) := by
      rw [h_average, integral_mul_const, integral_prod_mul (fun j ↦ G j j 1) F]
    _ = c * (l.dsCoeff x * l.dsCoeff b) * (if ν = l.lowestKType then 1 else 0) * c := by
      rw [h_x, h_b]
      field_simp

/-- The two cases of the projection formula in one identity, for every `b` in U(diag ε): for
`l = 2λ` with a gap and a weight ν that is `K`-dominant for `-l` and is Λ or has ν − Λ outside
`l.rootCone`, with c_λ = `l.dsCoeff` and m_w = `weightMinors w`, ∫_K conj(m_ν(k)) c_λ(x k b) dk is
∫_K |m_Λ|² · c_λ(x) c_λ(b) if ν = Λ, and `0` otherwise. -/
theorem New.integral_conj_weightMinors_mul_dsCoeff_eq_mul_ite (hg : l.HasGap h)
    (x b : USign ε) {ν : n → ℤ} (hν : IsKDominant ε (-l) ν)
    (h_cone : ν ≠ l.lowestKType → ν - l.lowestKType ∉ l.rootCone) :
    ∫ k : maxCompactU ε, conj (weightMinors ν k) * l.dsCoeff ↑(x * k * b) ∂haarK ε =
      l.lowestKType.kTypeNormSq * (l.dsCoeff x * l.dsCoeff b) *
        if ν = l.lowestKType then 1 else 0 := by
  -- Both sides are analytic along a path `c` from 1 to `b` and agree near 1. Being block diagonal
  -- for the trivial signs `1`, as `exists_analytic_path` asks, is no condition.
  obtain ⟨c, hc_zero, rfl, hc, -⟩ := exists_analytic_path (.inl rfl) b (by simp)
  let P (s : ℝ) : ℂ :=
    ∫ k : maxCompactU ε, conj (weightMinors ν k) * l.dsCoeff ↑(x * k * c s) ∂haarK ε
  let Q (s : ℝ) : ℂ := l.lowestKType.kTypeNormSq * (l.dsCoeff x * l.dsCoeff (c s)) *
    if ν = l.lowestKType then 1 else 0
  have hP (t : ℝ) : AnalyticAt ℝ P t :=
    (analyticAt_integral_conj_weightMinors_mul_dsCoeff ν x (c t)).restrictScalars.comp_of_eq (hc t)
      rfl
  have hQ (t : ℝ) : AnalyticAt ℝ Q t := by
    have h_coeff := (l.analyticAt_dsCoeff (c t)).restrictScalars.comp_of_eq (hc t) rfl
    fun_prop
  have h_near : ∀ᶠ s : ℝ in nhds 0, P s = Q s :=
    ((continuous_U_iff_matrix.2 (continuous_iff_continuousAt.2 fun t ↦ (hc t).continuousAt)
      ).tendsto' 0 1 hc_zero).eventually
        (eventually_integral_conj_weightMinors_mul_dsCoeff hg x hν h_cone)
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun t _ ↦ hP t) (fun t _ ↦ hQ t) h_near) 1

/-- Projection of c_λ to its lowest `K`-type Λ. For a parameter `l = 2λ` of gap h and `x`, `b` in
U(diag ε), ∫_K conj(m_Λ(k)) c_λ(x k b) dk = ∫_K |m_Λ|² · c_λ(x) c_λ(b), with K = U(diag ε)∩U(n)
carrying its Haar measure of mass one. Here c_λ = `l.dsCoeff`, Λ = `l.lowestKType`, and
m_Λ = `weightMinors Λ` is the function sending g to the product over all integers t of the principal
minor of g on {i | t ≤ Λ i}, each factor with t ≤ 0 divided by det g.

For the matrix coefficient of a unit highest weight vector this identity expresses, by Schur's
orthogonality relations for `K`, that the lowest `K`-type of the discrete series occurs once. -/
theorem New.integral_conj_weightMinors_lowestKType_mul_dsCoeff (hg : l.HasGap h) (x b : USign ε) :
    ∫ k : maxCompactU ε, conj (weightMinors l.lowestKType k) * l.dsCoeff ↑(x * k * b) ∂haarK ε =
      l.lowestKType.kTypeNormSq * (l.dsCoeff x * l.dsCoeff b) := by
  simpa using integral_conj_weightMinors_mul_dsCoeff_eq_mul_ite hg x b
    hg.isKDominant_lowestKType (absurd rfl)

end KTypeProjection
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.SchurOrthogonality
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.GL end GRHReadable.New.GL
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic representations of GL(n) on unitary groups: Schur orthogonality

A weight `(κ, e)` consists of the numbers `κ τ h` of columns of height `h` and an exponent `e τ` of
the determinant. Only the heights below `card n` enter the index type `New.WeylIndex n κ` and, for
square matrices, `New.schur`. `New.weylRep κ e g` is `∏ τ, det (g τ) ^ e τ` times `schur κ g`. These
representations are restricted to products of unitary groups `U(s)^Φ`. The file defines the
hermitian Gram form, which is invariant when all signs are `1` (`New.gramForm_conjWeylRep`, in
`Lib.GLn.SchurModule.SchurNorm`), and the highest vectors.

## Main definitions and results

* `New.conjWeylMatrix`, `New.conjWeylRep`: the conjugate action of weight `(κ, e)`, as matrices and
  as a representation: `g` acts by `New.weylRep κ e` at the entrywise complex conjugate of `g`.
* `New.gramForm`: the hermitian form `ξ* G η` of the Gram matrix `G = weylGramOver`.
* `New.decreasingPosition`, `New.highestVector`: the order that a vector `l` puts on the rows, and
  the evaluation vector at the frame of that order.
* `New.weylRep_coeff_eq_prod_weightMinors`: the matrix coefficient of `New.weylRep κ e` at a highest
  vector is a product of the functions `New.weightMinors`, products of principal minors.
* `New.schur_orthogonality`: Schur's orthogonality relations on the compact group U(n)^Φ.

Notions from other files:
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.WeylIndex`: The type of families of chosen standard fillings over the places, in the case
  where the row type is the same finite type n at every place, that is
  `WeylIndexFamily (fun _ ↦ n) κ`; `WeylIndexFamily` allows a row type n_τ at each place τ.
* `New.nablaBasis`: For a family i of chosen standard fillings, the polynomial b_i, the product over
  the places τ of the minor products of the fillings i_τ.
* `New.weylEval`: For an array y, the vector of the values b_i(y).
* `New.weightMinors`: For a matrix `g` and integer weights `l`, the product over integers `t` of the
  principal minor of `g` on `{i | t ≤ l i}`, each factor with `t ≤ 0` divided by `det g`.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.SchurNorm` and `Lib.GLn.SchurModule.MinorBasis` for sources.
-/

noncomputable section

/-!
## The conjugate representation, Gram form and highest vector

* `New.hcParameter`, `New.IsHCParam`: twice the Harish-Chandra parameter of a weight.
* `New.Exchange.schur_eq_one`: the Schur matrix when all columns have full height.
-/

section CompactRep

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  {R : Type} [CommRing R] (κ : Φ → ℕ → ℕ) (e : Φ → ℤ) (l : Φ → n → ℤ) {s : n → ℤˣ}

/-- The matrix representation of the product over places of the unitary groups of the diagonal
form of signs s: g acts by `New.weylRep` at the entrywise complex conjugate of g. -/
abbrev conjWeylMatrix :
    (Φ → USign s) →* Matrix (WeylIndexFamily (fun _ ↦ n) κ) (WeylIndexFamily (fun _ ↦ n) κ) ℂ :=
  (weylRep κ e).comp
    (MonoidHom.pi
      ((GeneralLinearGroup.map (starRingEnd ℂ)).comp <|
        (USign s).subtype.comp <| Pi.evalMonoidHom _ ·))

/-- The complex linear representation of the product over places of the unitary groups of signs
s on coordinate vectors of weight κ, acting by the matrices `New.conjWeylMatrix`. -/
def conjWeylRep : Representation ℂ (Φ → USign s) (WeylIndex n κ → ℂ) :=
  toLinAlgEquiv'.toMonoidHom.comp (conjWeylMatrix κ e)

/-! ### Highest vector and Harish-Chandra parameter -/

end New

end CompactRep

/-!
## Matrix coefficients and Schur's orthogonality relations on U(n)^Φ

* `New.exists_intertwining_mean`: averaging a matrix over a compact group gives an intertwiner.
-/

section SchurOrthogonality

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Fin _root_.Matrix.Fin _root_.Matrix.Norms.Operator _root_.GRHReadable.New.GL

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ} {s : n → ℤˣ}

/-- For each vector `ξ`, the map `g ↦ conjWeylRep κ e g ξ` is continuous on the product of unitary
groups of signs `s`. -/
@[fun_prop]
lemma continuous_conjWeylRep (ξ : WeylIndex n κ → ℂ) :
    Continuous (conjWeylRep (s := s) κ e · ξ) := by
  simp [conjWeylRep, weylRep, smul_mulVec]
  fun_prop

end New

end SchurOrthogonality

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Defs
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hom(S,T), the Weil representation and theta kernel of a pair, and data modulo an ideal

For hermitian spaces `S`, `T` (`New.Space`) of ranks `n`, `n'`, the `n' × n` matrices form a space
`Hom(S, T)`. The pair `(g, h)` acts on it by `x ↦ h x g⁻¹`. The Weil representation `New.Space.ω` of
that space restricts to the pair. Theta kernels are also built from a polynomial at the real places
and a function modulo an ideal at the finite places.

## Main definitions and results

* `New.Space.hom`, `New.G.onHom`: the space `Hom(S, T)` and the map `U(S) × U(T) → U(Hom(S, T))`.
* `New.pairWeil S T a b`: the representation of the pair, twisted by `a (det h) * b (det g)⁻¹`
  (`New.pairChar`), for characters `a, b` of `[U(1)]` (`New.AutChar`).
* `New.pairTheta`: the theta kernel, the theta functional `New.Space.θ` of
  `pairWeil S T a b (g, h) f`.
* `New.Modulus`: a non-zero ideal `𝔪` of `𝓞 E` such that no prime `w` divides it together with the
  complex conjugate of `w`; `New.Modulus.ResidueRing` is the finite ring `𝓞 E ⧸ 𝔪`,
  `New.Modulus.places` the set of primes dividing `𝔪` and `New.Modulus.reduction` a reduction map
  from `New.Ô E`.
* `New.modDatum`: the vector in the data space of `New.Space.hom S T` with real part `v`, with `Ψ`
  at the primes dividing `𝔪` (`New.Space.schrodingerOp`) and the vacuum elsewhere.
* `New.modKernel`: its theta kernel `New.pairTheta`, for `v` the Fock vector of a polynomial;
  `New.stdKernel`: this kernel for the standard characters `New.stdChar` of `S` and `T`.

Notions from other files:
* `New.Space`: a hermitian space over a CM field E with `CMType E` (a chosen embedding at each
  infinite place; it contains `NumberField E` and `IsCMField E`), with a point, given by a matrix J
  over E and x in GL_n(𝔸) with xᴴJx equal to diag(s), for a sign vector s, at the infinite places
  and 1 at the finite places; `𝒮 V` is the data space of such a space V, on which the Weil
  representation acts.
* `New.WeilData`: the fixed choices that the Weil representation needs, among them a splitting
  character `υ` of the ideles of E.
* `New.AutChar`: a continuous circle-valued character of U(1)(𝔸), the norm-one adeles of E, that is
  trivial on the elements coming from E.
* `New.Fock.polyVector`: the vector P(ζ(x)) exp(−|x|²/2) of the Fock space, for a polynomial P in
  the Fock coordinates ζ(x) of a real vector x.
* `New.Space.integrated`: the bilinear map (v, f) ↦ v ⊗ f = ∫ v(y) ϱ(y)f dy over real vectors y, for
  v in the Fock space and f in 𝒮(V), with ϱ the Heisenberg representation on 𝒮(V).

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence`, `Lib.Weil.MixedModel.ZeroTerm` and
`Lib.Adelic.Unitary.WeakApproximation` for sources.
-/

noncomputable section

namespace New

/-!
## The Weil representation and theta kernel of a pair of hermitian spaces

* `New.AutChar.spaceChar`: for a character `a` of `[U(1)]` and a rank `k`, the base change of `a`
  divided by the `k`-th power of the fixed splitting character `υ` of `New.WeilData`.
* `New.rankTwist`: the product of `a` with the `⌊n/2⌋`-th power of `υ` on norm-one ideles, for an
  index type of size `n`.
* `New.stdChar`: the standard character of a space, the power of `υ` on `[U(1)]` by the number
  of negative signs.
-/

section PairDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.WeilData

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s') {m m' R : Type*}
  (a b : AutChar E)

/-! ### The space of homomorphisms -/

/-- A matrix x read as the function (i, j) ↦ x_{ij} on pairs (row, column). -/
def matrixToVec (x : Matrix m' m R) (p : m' × m) : R := x p.1 p.2

section

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]

/-- For g in the finite adelic unitary group, the determinant of the element (1, g) of G, as an
adele of norm one. -/
@[simp]
abbrev detFin (s : n → ℤˣ) (g : Gf E n) : unitary (𝔸 E) := G.det (s := s) (1, g)

end

/-- The space `Hom(S, T)` of `n' × n` matrices, indexed by pairs (row, column): its Gram matrix is
the Kronecker product `J_T ⊗ (J_S⁻¹)ᵀ`, its point is `x_T ⊗ (x_S⁻¹)ᵀ` (with inverse
`x_T⁻¹ ⊗ x_Sᵀ`), and the coordinate `(i, j)` has the sign `s' i * s j`. -/
@[simps -isSimp J]
def Space.hom : Space E (n' × n) (homSigns s s') where
  J := T.J ⊗ₖ S.J⁻¹ᵀ
  x :=
    { val := T.x ⊗ₖ S.x⁻¹.1ᵀ
      inv := ↑T.x⁻¹ ⊗ₖ S.xᵀ
      val_inv := by simp [← mul_kronecker_mul, ← transpose_mul]
      inv_val := by simp [← mul_kronecker_mul, ← transpose_mul] }
  -- The identity is the Kronecker product of `gram_point` for `T` with the inverse transpose of
  -- `gram_point` for `S`.
  gram_point := by
    simp [gram_point, map_J_inv, map_kronecker, conjTranspose_nonsing_inv, conjTranspose_kronecker,
      conjTranspose_transpose_eq_transpose_conjTranspose, transpose_map, ← mul_kronecker_mul,
      ← transpose_mul]

/-! ### Characters, the action of the pair and the theta kernel -/

end PairDefs

/-!
## Moduli prime to their conjugates and data modulo an ideal

* `New.Modulus.liftFn`: a function of vectors modulo `𝔪` read on finite adelic vectors.
-/

section ModulusKernel

open _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.New.Space

section

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- A modulus: a nonzero ideal of O_E prime to its complex conjugate, that is, no prime w divides
it together with its conjugate w̄. -/
structure Modulus where
  /-- The ideal `𝔪` of the ring of integers of `E`. -/
  ideal : Ideal (𝓞 E)
  /-- The ideal is not zero. -/
  ne_bot : ideal ≠ ⊥
  /-- No prime `w` divides the ideal together with its complex conjugate `star w`. -/
  not_le_star (w : FinPlace E) : ideal ≤ w → ¬ideal ≤ star w

variable {E} (𝔪 : Modulus E)

namespace Modulus

/-- The residue ring O_E/𝔪 of the modulus 𝔪. -/
abbrev ResidueRing : Type _ := 𝓞 E ⧸ 𝔪.ideal

/-- The set of finite places of E that divide 𝔪. -/
def places : Set (FinPlace E) := {w : FinPlace E | 𝔪.ideal ≤ w}

/-- A chosen ring homomorphism Ô → O_E/𝔪, on the integral finite adeles Ô, extending reduction on
O_E, with kernel tÔ for an integral idele t equal to 1 off 𝔪. -/
def reduction : Ô E →+* 𝔪.ResidueRing := (exists_reduction_and_idele_generator 𝔪.ne_bot).choose

open scoped _root_.Classical in
/-- A function `Ψ` of vectors modulo `𝔪`, read on finite adelic vectors `x`. Multiplying by
`idem 𝔪.places` keeps the components at the primes dividing `𝔪` and sets the others to `0`. If the
result is integral, the value is `Ψ` of its reduction modulo `𝔪`; otherwise it is `0`. -/
@[simps -isSimp]
def liftFn {n : Type*} : ((n → 𝔪.ResidueRing) → ℂ) →ₗ[ℂ] (n → 𝔸f E) → ℂ where
  toFun Ψ x :=
    if h : ∀ i : n, idem 𝔪.places * x i ∈ Ô E then
      Ψ fun i ↦ 𝔪.reduction ⟨idem 𝔪.places * x i, h i⟩
    else 0
  map_add' Ψ Ψ' := by ext x; simp [dite_add_dite]
  map_smul' c Ψ := by ext x; simp [apply_dite (c * ·)]

end Modulus

end

end ModulusKernel

end New

/-!
## Lifts of functions modulo an ideal and the primitive character

For a modulus `𝔪`, a function `Ψ` on `n → 𝔪.ResidueRing` has a lift `𝔪.liftFn Ψ` to finite adelic
vectors.

* `New.Modulus.isSchwartzBruhat_liftFn`: the lift is Schwartz–Bruhat above `𝔪.places`
  (`New.IsSchwartzBruhat`).
-/

namespace New.Modulus

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.RingHom _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Space _root_.GRHReadable.New.stdLattice

section

variable {E : Type _} [Field E] [NumberField E] [IsCMField E] {n : Type _} [Fintype n]
  [DecidableEq n] (𝔪 : Modulus E) (Ψ : (n → 𝔪.ResidueRing) → ℂ) (x : Ô E)

/-! ### Reduction modulo `𝔪` and the generator of its kernel -/

/-- The finite idele `t` generates the modulus `𝔪` in the integral finite adeles `Ô E`, and it is
`1` away from `𝔪`. -/
structure IsGenerator (𝔪 : Modulus E) (t : (𝔸f E)ˣ) : Prop where
  /-- The idele `t` is integral. -/
  mem : t.val ∈ Ô E
  /-- The component of `t` at a place not dividing `𝔪` is `1`. -/
  apply_of_notMem (w : FinPlace E) (hw : w ∉ 𝔪.places) : t.val w = 1
  /-- The kernel of `𝔪.reduction` consists of the multiples of `t` in `Ô E`. -/
  reduction_eq_zero_iff (x : Ô E) : 𝔪.reduction x = 0 ↔ t⁻¹.val * x ∈ Ô E
  /-- The order of `t` at every place `w` is the multiplicity of `w` in `𝔪`. -/
  valued_apply (w : FinPlace E) : Valued.v (t.val w) = .exp (-multiplicity w.asIdeal 𝔪.ideal)
  /-- For a finite adele `y`, `𝔪 y ⊆ Ô E` if and only if `t y ∈ Ô E`. -/
  forall_smul_mem_iff (y : 𝔸f E) : (∀ c ∈ 𝔪.ideal, c • y ∈ Ô E) ↔ t.val * y ∈ Ô E

/-- Every modulus `𝔪` is generated in `Ô E` by a finite idele that is `1` away from `𝔪`. -/
lemma exists_generator : ∃ t : (𝔸f E)ˣ, 𝔪.IsGenerator t := by
  obtain ⟨-, -, t, ⟨h_mem, h_one, h_ker⟩, h_order, h_smul⟩ :=
    (exists_reduction_and_idele_generator 𝔪.ne_bot).choose_spec
  exact ⟨t, h_mem, h_one, h_ker, h_order, h_smul⟩

/-- A finite idele `t` generating `𝔪` in `Ô E`, chosen from `exists_generator`. It is integral,
and equal to `1` at the places not dividing `𝔪`. The kernel of `𝔪.reduction` consists of the
multiples of `t` in `Ô E`. See `generator_mem`, `generator_apply_of_notMem`,
`reduction_eq_zero_iff_generator_inv_mul_mem` and `valued_generator`. -/
noncomputable def generator : (𝔸f E)ˣ := 𝔪.exists_generator.choose

lemma isGenerator_generator : 𝔪.IsGenerator 𝔪.generator := 𝔪.exists_generator.choose_spec

/-- On global integers, `𝔪.reduction` is the usual reduction `𝓞 E → 𝓞 E ⧸ 𝔪`. -/
@[simp]
lemma reduction_algebraMap (a : 𝓞 E) : 𝔪.reduction (algebraMap (𝓞 E) (Ô E) a) = a :=
  (exists_reduction_and_idele_generator 𝔪.ne_bot).choose_spec.left a

lemma reduction_surjective : Surjective 𝔪.reduction := by
  rintro ⟨a⟩
  exact ⟨algebraMap (𝓞 E) (Ô E) a, 𝔪.reduction_algebraMap a⟩

lemma reduction_eq_zero_iff_generator_inv_mul_mem (x : Ô E) :
    𝔪.reduction x = 0 ↔ 𝔪.generator⁻¹.val * x ∈ Ô E :=
  𝔪.isGenerator_generator.reduction_eq_zero_iff x

/-! ### Lifting functions modulo `𝔪` -/

/-- Let `f` and `g` be ring homomorphisms to `S` from `𝓞 E ⧸ 𝔪` and from `Ô E`. If they agree on
every global integer, then `f (𝔪.reduction x) = g x` for every `x` in `Ô E`. -/
lemma apply_reduction_eq_of_algebraMap {S : Type*} [CommRing S] {f : 𝔪.ResidueRing →+* S}
    {g : Ô E →+* S} (h_agree : ∀ a : 𝓞 E, f a = g (algebraMap (𝓞 E) (Ô E) a)) :
    f (𝔪.reduction x) = g x := by
  -- `x` is congruent to a global integer modulo a nonzero `d` in `𝔪`, and both maps kill `d`
  obtain ⟨d, hd_mem, hd₀⟩ := 𝔪.ideal.ne_bot_iff.1 𝔪.ne_bot
  obtain ⟨a, c, hc⟩ : ∃ (a : 𝓞 E) (c : Ô E),
      algebraMap (𝓞 E) (Ô E) a - x = algebraMap (𝓞 E) (Ô E) d * c :=
    exists_dvd_algebraMap_sub hd₀ x
  have hfd : f (d : 𝔪.ResidueRing) = 0 := by simp [eq_zero_iff_mem.2 hd_mem]
  rw [← sub_eq_iff_comm.1 hc]
  simp [← h_agree, hfd]

/-- If `𝔪` divides `𝔫`, reduction modulo `𝔫` followed by `𝔫.ResidueRing → 𝔪.ResidueRing` is
reduction modulo `𝔪`. -/
@[simp]
lemma factor_reduction {𝔫 : Modulus E} (h_le : 𝔫.ideal ≤ 𝔪.ideal) :
    factor h_le (reduction 𝔫 x) = 𝔪.reduction x :=
  𝔫.apply_reduction_eq_of_algebraMap x fun a ↦ by rw [factor_mk, reduction_algebraMap]

end

variable {E : Type _} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n] (𝔪 : Modulus E)
  (Ψ : (n → 𝔪.ResidueRing) → ℂ) (x : Ô E) [WeilData E]

/-! ### The primitive character modulo `𝔪` -/

/-- Let 𝔪 be a modulus of the CM field E, where E carries Weil data. There is a primitive additive
character ψ′ of the residue ring `𝔪.ResidueRing` = O_E/𝔪 with ψ′(x mod 𝔪) = ψ₀(t⁻¹x) for all `x` in
`Ô E`. Here `t = 𝔪.generator` is the chosen finite idele generating 𝔪 in `Ô E`, and ψ₀ is the
character `selfDualAddChar E` of the finite adeles, z ↦ ψ_f(ȷαᾱz), built from the Weil data, for
which `Ô E` is self-dual. -/
lemma exists_isPrimitive_addChar :
    ∃ ψ' : AddChar 𝔪.ResidueRing ℂ, ψ'.IsPrimitive ∧
      ∀ x : Ô E, ψ' (𝔪.reduction x) = selfDualAddChar E (𝔪.generator⁻¹.val * x) :=
  exists_primitive_residue_addChar
    ⟨𝔪.reduction_surjective, 𝔪.reduction_eq_zero_iff_generator_inv_mul_mem⟩
    forall_selfDualAddChar_mul_eq_one_iff

/-- The character ψ′ of `𝔪.ResidueRing` with ψ′(x mod 𝔪) = ψ₀(t⁻¹x) for `x` in `Ô E`, where
`t = 𝔪.generator` (`New.Modulus.primAddChar_reduction`). It is primitive
(`New.Modulus.isPrimitive_primAddChar`) because `Ô E` is self-dual for ψ₀
(`forall_selfDualAddChar_mul_eq_one_iff`). -/
noncomputable def primAddChar : AddChar 𝔪.ResidueRing ℂ := 𝔪.exists_isPrimitive_addChar.choose

/-- For a modulus 𝔪 of the CM field E with Weil data, the character ψ′ = `𝔪.primAddChar` of O_E/𝔪
satisfies ψ′(x mod 𝔪) = ψ₀(t⁻¹x) for `x` in `Ô E`. Here `t = 𝔪.generator` is the chosen finite idele
generating 𝔪 in `Ô E`, and ψ₀ = `selfDualAddChar E` is the character z ↦ ψ_f(ȷαᾱz) of the finite
adeles given by the Weil data. -/
@[simp]
lemma primAddChar_reduction :
    𝔪.primAddChar (𝔪.reduction x) = selfDualAddChar E (𝔪.generator⁻¹ * x) :=
  𝔪.exists_isPrimitive_addChar.choose_spec.right x

end New.Modulus

/-!
## Kronecker products of rational matrices in the coordinates of Hom(V,T)

`New.Space.hom_point_inv_mul_kronecker` reads a Kronecker product A ⊗ Bᵀ of rational matrices in the
adelic coordinates of Hom(V,T): it is (x_T⁻¹A) ⊗ (Bx_V)ᵀ, x_V and x_T being the points of V and T.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.ThetaJets
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Jet series of theta functions and translation by rational vectors

Let V be a hermitian space with a point over a CM field E, with data space 𝒮(V). Let `α` be
the finite idele of the Weil data, let `finVec x` be the adelic vector `(0, α x)`, let
`finiteImage γ` be `α⁻¹ γ` in `(𝔸f E)ⁿ` (finite adeles) for γ in Eⁿ, so that
`finVec (finiteImage γ)` is `(0, γ)`, and let `V.ϱ (finVec x)` be translation along a finite vector
`x`. The file turns theta functions into Taylor series and Schur jet matrices, and defines when the
jets of two data are conjugate. For a standard space V it shows that translation by the finite image
of a rational vector acts on theta functions as the opposite real translation.

## Main definitions and results

* `New.Space.jetSeries`: the series of the theta values of `f` along the monomials; for standard `V`
  and `f` in the finite part it is the Taylor series of the theta function of `f`, scaled by `a`.
* `New.schurJet`: the matrix of jets of a power series along the entries of the Schur matrix.
* `New.Space.IsJetConjugate`: the jets of `f'` are the `σ`-conjugates of the jets of `f`, up to a
  permutation of the infinite places.
* `New.entireTheta_translate_finiteImage`: for standard `V`, `New.Space.entireTheta` turns
  translation by `finiteImage γ` into the twisted translation by `-realImage γ`.
* `New.semichar_finiteImage`: the semicharacter at the finite image of a rational vector is the
  inverse of the canonical multiplier at minus its real image.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.θ`, `New.Space.integrated`: The theta functional on the space `New.𝒮 V` of data, and
  the datum v ⊗ f for v in the Fock space and f in `New.𝒮 V`.
* `New.WeilData`: supplies the purely imaginary `j` (ȷ) in E, the finite idele `α` and the integer
  `traceOne` (c₀) with c₀ + c̄₀ = 1.
* `New.Space.entireTheta` sends `f` to `y ↦ f(y) exp(|y|²/2)` on real points; `New.Space.ϱ` is
  Heisenberg translation; `New.Space.finitePart` is the span of the finite translates of the vacuum.

## Relation to the literature

Known result: the theta functions of the Fock model of the adelic Weil representation. Source: Weil,
Sur certains groupes d'opérateurs unitaires. Part of a known result: Adelic Weil representation of a
unitary group and the invariant theta functional. See `Lib.Weil.MixedModel.ZeroTerm`.

See also `Lib.Weil.CompactLift.DefiniteThetaLift` and `Lib.Weil.DualPair.KernelLaws`.
-/

noncomputable section

/-!
## Standard spaces, Taylor series of theta functions and Schur jets

A weight `κ` gives the number `κ τ h` of columns of height `h` at the place `τ`.
`New.WeylIndexFamily (fun τ ↦ n) κ` indexes the coordinates of weight `κ` in rank `n` at each place.
`New.schur κ z` is the matrix of `z` in these coordinates. `New.jet R P F` is `P(∂) F` at `0`.
-/

namespace New

open _root_.NumberField _root_.MvPolynomial _root_.GRHReadable.Nat _root_.Nat _root_.Finsupp _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Fock

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} (V : Space E n s)

/-- The space `V` is standard: all its signs are `+1` and its point is the identity matrix. This
describes the standard space `stdSpace E n` without fixing the form in which the signs are
written. -/
class Space.IsStd (V : Space E n s) where
  /-- All signs at the infinite places are `+1`. -/
  signs_eq_one : s = 1
  /-- The point of `V` is the identity matrix. -/
  point_eq_one : V.x = 1

/-- The series in which the coefficient of `z ^ α` is `a ^ |α| / α!` times the theta functional of
`v ⊗ f`, where `v` is the Fock vector of the monomial `z ^ α`. If all signs of `V` are `+1` and `f`
lies in the finite part, it is the Taylor series at `0` of `z ↦ V.entireTheta f (a • z)`; this is
proved on each line through `0` in `New.Space.taylor_line_eq_subst_jetSeries`. -/
@[simps! -isSimp apply]
def Space.jetSeries (a : ℂ) : 𝒮 V →ₗ[ℂ] MvPowerSeries (InfinitePlace E × n) ℂ :=
  LinearMap.pi fun α ↦
    (a ^ α.degree / α.prod fun _ k ↦ (k ! : ℂ)) •
      (V.θ ∘L V.integrated (polyVector (realSigns E s) (monomial α 1))).toLinearMap

/-- `V.jetSeries a f` is the power series in variables indexed by `InfinitePlace E × n` whose
`z ^ α` coefficient is `a ^ |α| / α!` times `V.θ (V.integrated v f)`, with `v` the Fock vector of
`z ^ α`. Its jet `P(∂) (V.jetSeries a f)` at `0` is `V.θ` of `v ⊗ f` (`V.integrated v f`), where `v`
is the Fock vector of the polynomial `z ↦ P(a z)`. -/
@[simp]
lemma Space.jet_jetSeries_eq_theta (f : 𝒮 V) (P : MvPolynomial (InfinitePlace E × n) ℂ) (a : ℂ) :
    jet ℂ P (V.jetSeries a f) =
      V.θ
        (V.integrated (polyVector (realSigns E s) (aeval (fun i : InfinitePlace E × n ↦ a • X i) P))
          f) := by
  -- Both sides are additive in `P`, and on a monomial this is the definition of the coefficient:
  -- the factorials of `jet` cancel those of `jetSeries`.
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    have h_fact : (d.prod fun _ k ↦ (k ! : ℂ)) ≠ 0 := by simp [factorial_ne_zero]
    simp [jetSeries_apply, jet_monomial, bind₁_monomial, smul_pow, field, C_mul', prod_smul,
      prod_pow_eq_pow_sum, degree_apply, MvPowerSeries.coeff_apply]
  | add P Q hP hQ => simp [hP, hQ]

end New

/-! ## Conjugate jets and the constant term -/

namespace New.Space

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s}

/-- The constant term of the scaled Taylor series of `f` is the theta functional of the projection
of `f` onto the real vacuum. -/
@[simp]
lemma constantCoeff_jetSeries (t : ℂ) (f : 𝒮 V) :
    (V.jetSeries t f).constantCoeff = V.θ (V.projReal f) := by
  simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, jetSeries_apply,
    MvPowerSeries.coeff_apply]

end New.Space

/-!
## Rational vectors, translation of theta functions and the finite semicharacter

The laws for the translation and for the semicharacter follow from the invariance of vectors and
cocycles under rational points.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

namespace New

/-!
## Smooth forms for a group with rational points

Smooth forms for a group `G` with rational points `e : Γ →* G` and a representation `ρ` of `Γ` on
`V`.
-/

section SmoothForms

variable {G Γ V : Type*} [Group G] [Group Γ] [AddCommGroup V] [Module ℂ V] [TopologicalSpace G]
  [IsTopologicalGroup G] (e : Γ →* G) (ρ : Representation ℂ Γ V)

/-- Smooth forms: functions φ : G → V with φ(e(γ)g) = ρ(γ)φ(g) whose stabiliser under right
translation is open. -/
def SmoothForm : Submodule ℂ (G → V) := (smoothFunctions ℂ).toSubmodule ⊓ ρ.coindV e

/-- The representation of G on smooth forms by right translation. -/
@[simps! -fullyApplied apply_apply_coe]
def smoothFormRep : Representation ℂ G (SmoothForm e ρ) :=
  (rightRegular ℂ G V).subrepresentation (SmoothForm e ρ) fun a φ ⟨h_smooth, h_equivariant⟩ ↦ by
    refine ⟨(smoothFunctions ℂ).apply_mem_toSubmodule a h_smooth, fun γ g ↦ ?_⟩
    simp [mul_assoc, h_equivariant γ]

end SmoothForms

/-!
## Algebraic forms and a p-adic gauge of their values

The spaces of algebraic modular forms on the definite unitary group of the sum of `n` norms
(`New.stdSpace`), and the measure of their `p`-adic integrality.

* `New.weylGauge`: the largest `p`-adic size of a coordinate of the translate of a value `ξ` by
  the inverse of a finite adelic point `g`.

Values are coordinate vectors indexed by `New.WeylIndex`, on which matrices over any commutative
ring act by `New.weylRep`.
-/

section AlgFormDefs

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) {s : n → ℤˣ}
  {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

/-- The representation of the rational unitary group U(J)(E) on coordinate vectors of weight
(κ, e), through its components at the infinite places and `New.conjWeylRep`. A component acts
through its entrywise conjugate, which for signs all 1 is its inverse transpose. -/
@[simps! -isSimp apply]
def Space.weightRep (V : Space E n s) : Representation ℂ (U V.J) (WeylIndex n κ → ℂ) :=
  (conjWeylRep κ e).comp ((MonoidHom.fst (InfinitePlace E → USign s) (Gf E n)).comp V.ratEmbed)

variable (n) in
/-- Smooth algebraic forms of weight (κ, e) on the standard space `New.stdSpace E n`: functions φ on
the finite adelic unitary group with φ(γg) = ρ(γ)φ(g) for rational γ whose stabiliser under right
translation is open. -/
abbrev AlgForm : Submodule ℂ (Gf E n → WeylIndex n κ → ℂ) :=
  SmoothForm (stdSpace E n).embFin (weightRep κ e (stdSpace E n))

end AlgFormDefs

/-!
## From algebraic forms to functions on the adelic points

* `New.algFormCoeff`, `New.ofAlgForm`: the scalar function on all adelic points of a form.
-/

section AlgebraicFormDefs

open _root_.NumberField

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (l : InfinitePlace E → n → ℤ) {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- For a linear functional L on vectors of weight (κ, e), the linear map sending an algebraic form
φ to the function g ↦ L(ρ(g_∞⁻¹) φ(g_f)) on G, with ρ = `New.conjWeylRep`. -/
@[simps! -isSimp apply]
noncomputable def algFormCoeff (s : n → ℤˣ) (L : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) :
    AlgForm (E := E) n κ e →ₗ[ℂ] G E s → ℂ :=
  LinearMap.pi fun g ↦ L ∘ₗ conjWeylRep κ e g.1⁻¹ ∘ₗ
    LinearMap.domRestrict (LinearMap.proj g.2) (AlgForm n κ e)

lemma Space.IsStd.eq_stdSpace (V : Space E n 1) [IsStd V] : V = stdSpace E n := ext point_eq_one

/-- Induction principle for standard spaces (all signs `1`, point the identity matrix). To prove a
statement about every standard space with its proof of standardness, it suffices to prove it for
`New.stdSpace` with signs `1`. -/
@[elab_as_elim, induction_eliminator]
lemma Space.IsStd.std_induction {motive : ∀ (s : n → ℤˣ) (V : Space E n s), V.IsStd → Prop}
    (h : motive 1 (stdSpace E n) ⟨rfl, rfl⟩) {s : n → ℤˣ} {V : Space E n s} (hV : V.IsStd) :
    motive s V hV := by
  obtain rfl : s = 1 := hV.signs_eq_one
  obtain rfl : V = stdSpace E n := eq_stdSpace V
  exact h

end AlgebraicFormDefs

/-!
## The invariant pairing of smooth algebraic forms

Here V is a definite hermitian space (`New.Space` with all signs 1), and Γ is the image of the
rational unitary group in G_f under `New.Space.embFin`. A weight κ of type `New.Weight` is a pair:
κ.1 counts the columns of each height and κ.2 gives the powers of the determinant.

* `New.Space.forms`: the functions on G_f fixed by an open subgroup under right translation that
  transform on the left by the weight κ representation `New.Space.weightRep`.
* `New.Space.formTranslation`: the action of G_f on forms by right translation.

`New.classIntegral` is the integral over Γ\G_f normalised by vol K₀ = 1, with K₀ = `New.stdLevel`.
-/

section SmoothFormPairing

variable {E : Type} {n : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] (V : Space E n 1) (κ : Weight E)

/-- Algebraic modular forms of weight κ on a definite space V: functions f on G_f with open
right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep`. -/
def Space.forms : Submodule ℂ (Gf E n → WeylIndex n κ.1 → ℂ) :=
  SmoothForm V.embFin (V.weightRep κ.1 κ.2)

/-- The representation of the finite adelic unitary group on forms of weight κ on V by right
translation. -/
@[simps! -fullyApplied apply_apply_coe]
def Space.formTranslation : Representation ℂ (Gf E n) (V.forms κ) :=
  (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)).subrepresentation (V.forms κ) fun a φ hφ ↦
    (smoothFormRep V.embFin (weightRep κ.1 κ.2 V) a ⟨φ, hφ⟩).property

end SmoothFormPairing

end New

/-!
## Harish-Chandra parameters, formal degrees and dimension

Facts on `New.IsHCParam κ e l`: the vector `l` lists, at each place and in some order, twice the
Harish-Chandra parameter `λ + ρ` of the weight `(κ, e)` of the compact group `U(n)`.
`New.hcParameter` is that vector as a decreasing sequence, and `New.decreasingPosition` is the
position of an index in it.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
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

/-- Let `l = 2λ` be a parameter of gap `h` for the signs `ε`: its entries are distinct and of the
parity of `card n - 1`, and `|λ i - λ j| ≥ h` when `ε i ≠ ε j`. Then the function `c_λ = l.dsCoeff`
satisfies `‖c_λ(g)‖ ≤ 1` for every `g` in `U(diag ε)`. -/
theorem DiscreteSeries.norm_dsCoeff_le_one (hg : l.HasGap h) (g : USign ε) : ‖l.dsCoeff g‖ ≤ 1 := by
  -- with exponent `0` the determinant factor is `1`
  simpa using norm_dsCoeff_sq_mul_det_pow_le_one hg (Nat.zero_le h) g

/-! ### Smearing -/

/-- Let n ≥ 1, let λ have gap 500n³+A, and let w be integrable on G = U(diag ε) with ∫_K
conj(m_Λ(k)) w(k⁻¹g) dk = ∫_K |m_Λ|² · w(g) for all g (m_Λ = `New.weightMinors` of the lowest K-type
Λ, and dk = `haarK ε` is the Haar measure of mass one on K = U(diag ε) ∩ U(n)).
Then ∫ w(g)c_λ(xga) dg = c_λ(x) ∫ w(g)c_λ(ga) dg. -/
theorem integral_mul_dsCoeff_translate [Nonempty n] (hg : l.HasLargeGap A) {w : USign ε → ℂ}
    (hw_int : Integrable w)
    (hw_type : ∀ g : USign ε,
      ∫ k : maxCompactU ε, conj (weightMinors l.lowestKType k) * w (k.val⁻¹ * g) ∂haarK ε =
        l.lowestKType.kTypeNormSq * w g)
    (x a : USign ε) :
    ∫ g : USign ε, w g * l.dsCoeff (x * g * a :) =
      l.dsCoeff x * ∫ g : USign ε, w g * l.dsCoeff (g * a :) := by
  -- Average over `K` against `conj (weightMinors l.lowestKType k)`. Putting `k` on `dsCoeff` gives
  -- the right side by `h_proj`, putting it on `w` gives the left side by `hw_type`; both carry
  -- the factor `kTypeNormSq ≠ 0`.
  have h_proj (g : USign ε) : ∫ k : maxCompactU ε,
      conj (weightMinors l.lowestKType k.val) * l.dsCoeff (x * (k.val * (g * a))) ∂haarK ε =
        l.lowestKType.kTypeNormSq * (l.dsCoeff x * l.dsCoeff (g * a)) := by
    simpa [mul_assoc] using integral_conj_weightMinors_lowestKType_mul_dsCoeff hg x (g * a)
  have h_eq : ∫ g : USign ε, (l.lowestKType.kTypeNormSq * w g) * l.dsCoeff (x * g * a :) =
      ∫ g : USign ε, w g * (l.lowestKType.kTypeNormSq * (l.dsCoeff x * l.dsCoeff (g * a :))) := by
    -- both sides are the double integral over `K` and the group
    obtain ⟨h_on_coeff, h_on_w⟩ :=
      integral_conv (k := fun k ↦ conj (weightMinors l.lowestKType k)) (ν := haarK ε) (↑)
        (integrable_of_compactSpace (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])))
        hw_int (.of_continuous ⟨1, fun g ↦ norm_dsCoeff_le_one hg (x * g * a)⟩)
    simpa [hw_type, h_proj, mul_assoc] using h_on_w.symm.trans h_on_coeff
  -- cancel the constant `kTypeNormSq`
  simpa [mul_left_comm (w _), mul_assoc, integral_const_mul, ne_of_gt] using h_eq

variable [Nonempty n]

/-- Let the index type n be nonempty, and let l = 2λ have gap 500n³+A, where n is its cardinality.
Every function f in U(𝔤)c_λ, the space generated by c_λ = `l.dsCoeff` under right derivatives, is a
smearing of c_λ. That is, there is a smooth function β of compact support on U(diag ε) (an element
of `New.DiscreteSeries.Bumps`) with f(g) = ∫ β(y⁻¹) c_λ(gy) dy for all g, which is
`New.DiscreteSeries.smear` of c_λ applied to β. -/
theorem exists_smear_dsCoeffSmooth_eq (hg : l.HasLargeGap A) (f : l.DsModule) :
    ∃ β : Bumps ε, (smear l.dsCoeffSmooth.1) β = f.1 := by
  -- The range of `smear` is stable under `𝔤` (`rightDeriv_smear`), so it suffices that it
  -- contains `c_λ`. Smear with `β g = b(g g*)² c_λ(g)` for a bump `b` at `0`: this is a nonzero
  -- multiple of `c_λ`.
  let b : ContDiffBump (0 : Matrix n n ℂ) := default
  obtain ⟨P, hP⟩ := l.dsCoeffSmooth.2
  have hP_apply (g : USign ε) : P.1 g.1.1 = l.dsCoeff g := congrFun hP g
  have h_smooth : ContDiff ℝ (⊤ : ℕ∞) fun x : Matrix n n ℂ ↦ ↑(b (x * star x) ^ 2) * P.1 x := by
    have h_self_star : ContDiff ℝ (⊤ : ℕ∞) fun x : Matrix n n ℂ ↦ x * star x :=
      contDiff_id.mul (starL' ℝ).contDiff
    exact (ofRealCLM.contDiff.comp ((b.contDiff.comp h_self_star).pow 2)).mul P.2
  have h_supp : HasCompactSupport fun g : USign ε ↦ ↑(b (g * star g.1.1) ^ 2) * l.dsCoeff g :=
    .intro (isCompact_U_norm_le √b.rOut) (by
      simp +contextual [b.zero_of_le_dist, CStarRing.norm_self_mul_star, sqrt_lt', sq, le_of_lt])
  -- as a smooth function with compact support, this is a bump `β`
  obtain ⟨β, hβ⟩ : ∃ β : Bumps ε, ∀ g : USign ε,
      β.1.1 g = ↑(b (g * star g.1.1) ^ 2) * l.dsCoeff g :=
    ⟨⟨⟨_, ⟨_, h_smooth⟩, funext fun g ↦ by simp [← hP_apply]⟩, h_supp⟩, fun _ ↦ rfl⟩
  -- `g ↦ β g⁻¹` has the left `K`-type of `conj c_λ`, as `b (g⁻¹ g⁻¹*)` is left `K`-invariant in `g`
  have h_type (g : USign ε) :
      ∫ k : maxCompactU ε, conj (weightMinors l.lowestKType k) * β.1.1 (k.1⁻¹ * g)⁻¹ ∂haarK ε =
        l.lowestKType.kTypeNormSq * β.1.1 g⁻¹ := by
    set c : ℂ := ↑(b (g⁻¹.1.1 * star g⁻¹.1.1) ^ 2) with hc
    have h_translate (k : maxCompactU ε) : β.1.1 (k.1⁻¹ * g)⁻¹ = c * l.dsCoeff ↑(g⁻¹ * k) := by
      simp [hβ, hc, star, ← maxCompactU.coe_inv, mul_assoc]
    have h_proj :
        ∫ k : maxCompactU ε, conj (weightMinors l.lowestKType k) * l.dsCoeff ↑(g⁻¹ * k) ∂haarK ε =
          l.lowestKType.kTypeNormSq * l.dsCoeff ↑g⁻¹ := by
      simpa using integral_conj_weightMinors_lowestKType_mul_dsCoeff hg g⁻¹ 1
    simp_rw [h_translate, mul_left_comm _ c]
    rw [integral_const_mul, h_proj, hβ, mul_left_comm]
  have h_smear : (smear l.dsCoeffSmooth.1) β =
      ((∫ g : USign ε, β.1.1 g⁻¹ * l.dsCoeff g) • l.dsCoeffSmooth).1 := by
    ext x
    have hβ_int : Integrable fun g : USign ε ↦ β.1.1 g⁻¹ := by
      simpa using integrable_bump_inv_smul (E := ℂ) 1 β
    simpa [mul_comm (dsCoeff ..)] using integral_mul_dsCoeff_translate hg hβ_int h_type x 1
  -- the factor is the integral of `b(…)² |c_λ(g)|² ≥ 0`, which is positive at `g = 1`
  have h_factor : ∫ g, β.1.1 g⁻¹ * l.dsCoeff g ≠ 0 := by
    have h_pos : 0 < ∫ g : USign ε, ‖β.1.1 g⁻¹ • l.dsCoeff g‖ :=
      integral_pos_of_integrable_nonneg_nonzero (x := 1) (by fun_prop)
        (integrable_bump_inv_smul _ β).norm (fun _ ↦ norm_nonneg _)
        (by simp [hβ, b, ContDiffBump.one_of_mem_closedBall, default])
    simpa [hβ, ↓dsCoeff_inv hg, ← ofReal_pow, ← ofReal_mul, mul_assoc, conj_mul',
      integral_complex_ofReal] using h_pos.ne'
  let S : Submodule ℂ (SmoothU ε ℂ) := (smear l.dsCoeffSmooth.1).range.submoduleOf (SmoothU ε ℂ)
  have h_generator : l.dsCoeffSmooth ∈ S := (smul_mem_iff _ h_factor).1 ⟨β, h_smear⟩
  refine mem_sInf.1 f.2 S ⟨h_generator, ?_⟩
  rintro i j - v ⟨α, hα⟩
  exact ⟨_, rightDeriv_smear _ _ hα _⟩

namespace HCParam.HasLargeGap

/-! ### Decay, integrability and the product formula -/

/-- For n ≥ 1, `l = 2λ` a parameter for ε of gap 500n³+A, f in U(𝔤)c_λ and a natural number
c ≤ 500n³+A, there is K with |f(g)| ≤ K(2/‖g‖)^c for all g in U(diag ε). Here c_λ is `dsCoeff`,
U(𝔤)c_λ is the space of smooth functions on U(diag ε) generated by c_λ under right derivatives, and
‖g‖ is the norm of g as a complex matrix. -/
theorem exists_decay_bound (hg : l.HasLargeGap A) (f : l.DsModule) (c : ℕ)
    (hc : c ≤ gapThreshold n A) :
    ∃ K : ℝ, ∀ g : USign ε, ‖f.1.1 g‖ ≤ K * (2 / ‖(g : Matrix n n ℂ)‖) ^ c := by
  -- `f g = ∫ α(y⁻¹) c_λ(g y) dy`, and `‖g‖ ≤ ‖g y‖ ‖y⁻¹‖` carries the decay of `c_λ` over to `f`
  obtain ⟨α, hα⟩ := exists_smear_dsCoeffSmooth_eq hg f
  have h_int : Integrable fun y : USign ε ↦ ‖α.1.1 y⁻¹‖ * ‖y⁻¹.1.1‖ ^ c := by
    simpa [← U.norm_inv] using (integrable_bump_inv_smul (E := ℂ) (fun y ↦ ‖y⁻¹.1.1‖ ^ c) α).norm
  refine ⟨∫ y : USign ε, ‖α.1.1 y⁻¹‖ * ‖y⁻¹.1.1‖ ^ c, fun g ↦ ?_⟩
  rw [← hα, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (h_int.mul_const _) (.of_forall fun y ↦ ?_)
  grw [norm_smul, dsCoeffSmooth, norm_dsCoeff_le_pow hg hc, mul_assoc, ← mul_pow]
  gcongr
  simpa [field] using norm_mul_le (g * y).1.1 y⁻¹.1.1

/-- For `n ≥ 1` and a natural number `c > 8 n²`, the function `g ↦ (2 / ‖g‖) ^ c` is integrable on
`U(diag ε)`, where `‖g‖` is the operator norm. -/
theorem _root_.GRHReadable.New.integrable_two_div_norm_pow {c : ℕ} (hc : 8 * Fintype.card n ^ 2 < c) :
    Integrable fun g : USign ε ↦ (2 / ‖(g : Matrix n n ℂ)‖) ^ c := by
  simpa using (integral_decay_le volume (j := .id (USign ε)) .monoidHom_id hc 1).1

/-- For `λ` of gap `500 n³ + A`, `f` in `U(𝔤) c_λ` and a natural number `C ≤ A + 1`, the function
`g ↦ f g * ‖g‖ ^ C` is integrable on `U(diag ε)`, where `‖g‖` is the operator norm. -/
theorem integrable_mul_norm_pow (hg : l.HasLargeGap A) (f : l.DsModule) (C : ℕ) (hC : C ≤ A + 1) :
    Integrable fun g : USign ε ↦ f.val.val g * (‖(g : Matrix n n ℂ)‖ : ℂ) ^ C := by
  -- Decay of order `C + N` absorbs the weight `‖g‖ ^ C` and leaves order `N`, the least
  -- for which `integrable_two_div_norm_pow` gives integrability.
  let N : ℕ := 8 * Fintype.card n ^ 2 + 1
  have h_order : C + N ≤ gapThreshold n A := by
    unfold gapThreshold N
    nlinarith [Fintype.card_pos (α := n), pow_pos (Fintype.card_pos (α := n)) 2]
  obtain ⟨K, hK⟩ := hg.exists_decay_bound f (C + N) h_order
  refine ((integrable_two_div_norm_pow (c := N) (Nat.lt_succ_self _)).const_mul (K * 2 ^ C)).mono'
    (by fun_prop) (.of_forall fun g ↦ ?_)
  grw [norm_mul, hK, pow_add]
  simp [field, div_pow]

/-- For `λ` of gap `500 n³ + A`, every function in `U(𝔤) c_λ` is integrable. -/
theorem integrable (hg : l.HasLargeGap A) (f : l.DsModule) : Integrable f.val.val := by
  simpa using hg.integrable_mul_norm_pow f 0 (Nat.zero_le _)

/-- For `λ` of gap `500 n³ + A`, every function in `U(𝔤) c_λ` is square integrable. -/
theorem memLp (hg : l.HasLargeGap A) (f : l.DsModule) : MemLp f.val.val 2 := by
  -- `f` is integrable and bounded (decay of order `0`), hence square integrable.
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ g : USign ε, ‖f.val.val g‖ ≤ K := by
    simpa using hg.exists_decay_bound f 0 (Nat.zero_le _)
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  simpa [sq] using (hg.integrable f).norm.mul_bdd (by fun_prop) (.of_forall (by simpa using hK))

/-- For signs `ε` with `n` nonempty and a parameter `l = 2λ` of gap `500 n³ + A`, the formal degree
`deg_λ` is positive; `deg_λ` is the reciprocal of the integral of `|c_λ|²` over `U(diag ε)` for the
Haar measure `haarU`. -/
@[simp]
lemma _root_.GRHReadable.New.formalDegree_pos (hg : l.HasLargeGap A) : 0 < l.formalDegree := by
  -- the inverse is the integral of `|c_λ|²`, which is continuous, nonnegative and `1` at `1`
  exact inv_pos.2 (integral_pos_of_integrable_nonneg_nonzero (x := 1) (by fun_prop)
    (hg.memLp l.dsGenerator).norm.integrable_sq (fun _ ↦ sq_nonneg _) (by simp))

/-! ### The model in `L²` -/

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
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

@[fun_prop]
theorem continuous_dsKernel : Continuous l.dsKernel := by fun_prop [dsKernel]

/-! ### The operator `π(f)` -/

attribute [local fun_prop] IsUnitaryRep.continuous

/-! ### The kernel `e_λ`, its bump function, and the operator `π(e_λ)` -/

/-! ### Rigidity of highest vectors -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.ZeroTerm
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.New.IsIntMatrix end GRHReadable.New.IsIntMatrix
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Zero term and mixed model of the Weil representation: slices and θ as a sum of slices

This file works with a splitting (Witt decomposition) `D` of `V = (range l ⊕ range k) ⊥ ι V₀`.
A vector `f` of `𝒮 V` is applied to an adelic vector `x` through its theta function:
`f x = θ (ϱ(x) f)` (`New.Space.theta_rho`). The file defines the zero term ev = `D.zeroTerm` :
𝒮 V → 𝒮 V₀ and the slices f[x] = `D.slice x f` = ev(ϱ(l x) f), and proves that the slices obey
the mixed law. It shows that zero terms can be taken in stages and that the zero term depends only
on `ι` and the span of `k`. It studies families obeying the mixed law at adapted points, bounds
sums of slices over rational points and writes θ_V as the sum of θ_{V₀} over the slices.

## Main definitions and results

* `New.Space.Splitting.zeroTerm`: the zero term `𝒮 V → 𝒮 V₀`, the mean of `f (ι y + k b)` over
  `b ∈ 𝔸^p / E^p`; `New.Space.Splitting.slice x` is `D.zeroTerm ∘L V.ϱ (D.lAdelic *ᵥ x)`.
* `New.Space.Splitting.tsum_enorm_slice_le`, `New.Space.Splitting.hasSum_theta_slice`:
  over the rational points `ξ`, `∑_ξ ‖f[ξ]‖ ≤ M ‖f‖` and `θ_V f = ∑_ξ θ_{V₀} (f[ξ])`.
* `New.Space.Splitting.IsAdapted.slice_omega_vacElem`: for `g` adapted to `t`, the slices of
  ω(g) vac are a nonzero constant times `‖vacuumFn (tᴴ x)‖ ^ 2` times the vacuum of `V₀`. The case
  of any `g` when `V₀` is zero needs the Iwasawa decomposition and is
  `New.Space.Splitting.exists_slice_omega_vacElem_of_isEmpty`, in
  `Lib.SiegelWeil.Formula.LagrangianZeroTerms`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.Splitting`: A decomposition V = (lE^p ⊕ kE^p) ⊥ ιV₀ over E: isotropic frames l, k with
  l*Jk = 1, an isometry ι from V₀ orthogonal to both, and rk V = rk V₀ + 2p.
* `New.Space.Splitting.IsMixedLaw`: The law T x (ϱ(la + ιw + kb) f) = β(2x + a, b) ϱ(w) T (x + a) f
  of a mixed Schrödinger model, for maps `T x : 𝒮 V → 𝒮 V₀` with `x` in `𝔸^p`.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ThetaInvariance` for sources.
-/

noncomputable section

namespace New.Space.Splitting

/-!
## The zero term and the slices

The Heisenberg operators `V.ϱ y` and the unitary group (`V.ω g`) act on the Banach space `𝒮 V`.
`D.lAdelic`, `D.iAdelic`, `D.kAdelic` are the frames l, ι, k in adelic coordinates. `D.lCoord`,
`D.iCoord`, `D.kCoord` send `l a + ι w + k b` to `a`, `w`, `b`.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.IsDualFamily _root_.NumberField _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.ContinuousLinearMap

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₀ p : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} (x) (f : 𝒮 V)

/-- For a splitting, f in 𝒮(V) and an adelic vector y of V₀, the function b ↦ f(ιy + kb) on 𝔸^p
is continuous and periodic under E^p. -/
lemma isContPeriodic_along_k (y : n₀ → 𝔸 E) :
    IsContPeriodic (New.ratVectors E p) fun b : p → 𝔸 E ↦ f (D.iAdelic *ᵥ y + D.kAdelic *ᵥ b) := by
  refine ⟨by fun_prop, fun γ hγ x ↦ ?_⟩
  -- The vector `k γ` is rational, so `f` is quasi-periodic under it; at `z = ι y + k x` the factor
  -- `β (k γ) z` is 1, as `k` is orthogonal to itself and to `ι`.
  have quasi (z : n → 𝔸 E) : (adelicHeisenberg E s).β (D.kAdelic *ᵥ γ) z * f (D.kAdelic *ᵥ γ + z) =
    f z :=
    calc _ = V.ϱ z f (D.kAdelic *ᵥ γ) := (V.rho_apply ..).symm
      _ = f z := V.isThetaFunctional_rawTheta.left _ (D.kAdelic_mulVec_mem_ratVectors hγ) _
  simpa [D.beta_eq_coords, add_left_comm, mulVec_add] using quasi (D.iAdelic *ᵥ y + D.kAdelic *ᵥ x)

/-- The mean of `f (ι y + k b)` over `b ∈ 𝔸^p / E^p`, as a function of `y`, defines a bounded
linear map from `𝒮 V` to `𝒮 V₀`. -/
lemma exists_zeroTerm :
    ∃ L : 𝒮 V →L[ℂ] 𝒮 V₀, ∀ (f : 𝒮 V) (y : n₀ → 𝔸 E), L f y =
      quotMean (New.ratVectors E p) fun b : p → 𝔸 E ↦ f (D.iAdelic *ᵥ y + D.kAdelic *ᵥ b) := by
  -- Take a point g that splits the coordinates of V into those of the hyperbolic space and of V₀.
  -- The mean ℓ along range k, read through ω(g), satisfies ℓ(w ⊠ v) = c(w) θ(v). So L ω(g) has
  -- to be c ⊠ 1, which is bounded on the translated vacua and hence extends to 𝒮(V).
  obtain ⟨g, -, e, hs, hg⟩ := D.exists_isAdapted_and_frame_eq 1
  have h_coord (w : n₀ → 𝔸 E) : D.iAdelic *ᵥ w = g.adeleMatrix *ᵥ (0 ⊕ᵥ w) ∘ e.symm := by
    simpa [submatrix_mulVec_equiv, frameAt, fromCols_mul_fromBlocks] using
      congrArg (mulVec · (0 ⊕ᵥ w)) hg
  let F (q : (p → 𝔸 E) ⧸ New.ratVectors E p) : 𝒮 V →L[ℂ] ℂ :=
    V.rawTheta ∘L V.ϱ (D.iAdelic *ᵥ 0 + D.kAdelic *ᵥ q.out) ∘L V.ω g
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : 𝒮 V →L[ℂ] ℂ, ∀ f,
      ℓ f = quotMean (New.ratVectors E p) fun b ↦ V.ω g f (D.iAdelic *ᵥ 0 + D.kAdelic *ᵥ b) :=
    ⟨_, strongIntegral_apply _ F fun f ↦ (D.isContPeriodic_along_k _ 0).integrable_out⟩
  -- Translating along the coordinates of V₀ moves the base point of the mean.
  have h_shift (y : n₀ → 𝔸 E) (f : 𝒮 V) : ℓ (V.ϱ ((0 ⊕ᵥ y) ∘ e.symm) f) =
      quotMean (New.ratVectors E p) fun b ↦ V.ω g f (D.iAdelic *ᵥ y + D.kAdelic *ᵥ b) := by
    simp [hℓ, ← h_coord, D.beta_eq_coords, add_comm, omega_rho]
  have h_prod (y : n₀ → 𝔸 E) (w : 𝒮 (hyperbolicSpace E p)) (v : 𝒮 V₀) :
      boxProd hs w (V₀.ϱ y v) = V.ϱ ((0 ⊕ᵥ y) ∘ e.symm) (boxProd hs w v) := by
    simp [← boxProd_rho]
  -- For rational γ the vector ιγ is rational, so v ↦ ℓ(w ⊠ v) is invariant.
  have h_inv (w : 𝒮 (hyperbolicSpace E p)) : V₀.IsRatInvariant (ℓ ∘L boxProd hs (V₂ := V₀) w) := by
    rintro _ ⟨γ, rfl⟩ (v : 𝒮 V₀)
    change ℓ (boxProd hs w (V₀.ϱ (V₀.vecAtPoint γ) v)) = ℓ (boxProd hs w v)
    rw [h_prod, h_shift, hℓ]
    congr! 2 with b
    simpa [D.beta_eq_coords, ← iAdelic.eq_1, ← V₀.ratMap_mulVec_vecAtPoint] using
      V.apply_vecAtPoint_add _ (D.i *ᵥ γ) (D.kAdelic *ᵥ b)
  -- An invariant functional is its value at a fixed vector u times θ, so c(w) = ℓ(w ⊠ u).
  obtain ⟨u, hu⟩ := V₀.isThetaFunctional_rawTheta.exists_eq_apply_smul
  let c : 𝒮 (hyperbolicSpace E p) →L[ℂ] ℂ :=
    ℓ ∘L (boxProd hs (V₁ := hyperbolicSpace E p) (V₂ := V₀)).flip u
  have hc (w : 𝒮 (hyperbolicSpace E p)) (v : 𝒮 V₀) : ℓ (boxProd hs w v) = c w * V₀.rawTheta v :=
    DFunLike.congr_fun (hu _ (h_inv w)) v
  -- `K z` is the image under c ⊠ 1 of ϱ(z) vac = ϱ(z₁) vac ⊠ ϱ(z₂) vac.
  let K (z : n → 𝔸 E) : 𝒮 V₀ :=
    c ((hyperbolicSpace E p).ϱ (z ∘ e ∘ .inl) (hyperbolicSpace E p).vacElem) • V₀.ϱ (z ∘ e ∘ .inr)
      V₀.vacElem
  have hK_bdd (z : n → 𝔸 E) : ‖K z‖ ≤ ‖c‖ * ‖(hyperbolicSpace E p).vacElem‖ * ‖V₀.vacElem‖ := by
    grw [norm_smul, c.le_opNorm]
    simp [Heisenberg.Rep.norm_map]
  have h_vac (y : n₀ → 𝔸 E) (z : n → 𝔸 E) :
      V₀.rawTheta (V₀.ϱ y (K z)) = ℓ (V.ϱ ((0 ⊕ᵥ y) ∘ e.symm) (V.ϱ z V.vacElem)) := by
    rw [← boxProd_vacElem hs (V₁ := hyperbolicSpace E p) (V₂ := V₀), rho_boxProd hs z, ← h_prod, hc,
      map_smul, map_smul, smul_eq_mul]
  -- `exists_lift` gives a bounded `T` that acts as if it sent ϱ(z) vac to `K z`: an identity
  -- M (K z) = N (ϱ(z) vac) for all z implies M ∘ T = N.
  obtain ⟨T, hT⟩ := exists_lift (H := adelicHeisenberg E s) (Y := ℂ) (K := K) (by fun_prop) hK_bdd
  refine ⟨T ∘L V.ω g⁻¹, fun f y ↦ ?_⟩
  calc T (V.ω g⁻¹ f) y = ℓ (V.ϱ ((0 ⊕ᵥ y) ∘ e.symm) (V.ω g⁻¹ f)) :=
      hT (V₀.rawTheta ∘L V₀.ϱ y) (ℓ ∘L V.ϱ _) (h_vac y) _
    _ = _ := by simp [h_shift, rep_apply_apply]

/-- The zero term along k: the bounded map 𝒮(V) → 𝒮(V₀) with (ev f)(y) the mean of f(ιy + kb)
over b in 𝔸^p modulo E^p. Here f(x) = θ(ϱ(x)f) is the theta function of f. -/
noncomputable def zeroTerm : 𝒮 V →L[ℂ] 𝒮 V₀ := D.exists_zeroTerm.choose

/-- The zero term of f at y is the mean of f(ιy + kb) over b in 𝔸^p / E^p. -/
lemma zeroTerm_apply (y : n₀ → 𝔸 E) : D.zeroTerm f y =
    quotMean (New.ratVectors E p) fun b : p → 𝔸 E ↦ f (D.iAdelic *ᵥ y + D.kAdelic *ᵥ b) :=
  D.exists_zeroTerm.choose_spec f y

/-- For a Witt decomposition `D` of `V` with isotropic frame `k` and complement `V₀`, the zero term
`D.zeroTerm : 𝒮(V) → 𝒮(V₀)` averages the theta function of `f` over translates by `k 𝔸^p` modulo
`E^p`. It is unchanged when `f` is first moved by `V.ϱ` at `D.kAdelic *ᵥ x`, which is the vector
`k x` in standard coordinates, for every `x : p → 𝔸 E` (a vector of 𝔸^p). -/
lemma zeroTerm_rho_kAdelic : D.zeroTerm (V.ϱ (D.kAdelic *ᵥ x) f) = D.zeroTerm f := by
  ext y
  -- The mean over b is invariant under translation by x.
  rw [zeroTerm_apply, zeroTerm_apply, ← quotMean_translate (D.isContPeriodic_along_k f y) x]
  simp [D.beta_eq_coords, add_assoc, mulVec_add]

lemma zeroTerm_rho_iAdelic : D.zeroTerm (V.ϱ (D.iAdelic *ᵥ x) f) = V₀.ϱ x (D.zeroTerm f) := by
  ext
  simp [zeroTerm_apply, D.beta_eq_coords, add_right_comm, mulVec_add]

/-- The slice at x in 𝔸^p: the bounded map f ↦ f[x] = ev(ϱ(lx)f) from 𝒮(V) to 𝒮(V₀), where ev is the
zero term `New.Space.Splitting.zeroTerm`. -/
noncomputable def slice (x : p → 𝔸 E) : 𝒮 V →L[ℂ] 𝒮 V₀ := D.zeroTerm ∘L V.ϱ (D.lAdelic *ᵥ x)

lemma slice_zero : D.slice 0 = D.zeroTerm := by
  ext
  simp [slice]

/-- For a Witt decomposition `D` of `V` as `(l E^p ⊕ k E^p) ⊥ ι V₀`, the slices
`D.slice x : f ↦ f[x]` (x in 𝔸^p) satisfy the mixed Schrödinger law
`New.Space.Splitting.IsMixedLaw`: (ϱ(la + ιw + kb)f)[x] = ψ(½ȷ b*(2x + a)) ϱ(w) f[x + a], for x, a,
b in 𝔸^p, w an adelic vector of V₀ and f in 𝒮(V). Here the phase is the bicharacter `β (2 x + a) b`
of `adelicHeisenberg E 1`, and ȷ = −ȷ̄ is the element of E from the Weil data. -/
@[simp]
lemma isMixedLaw_slice : D.IsMixedLaw D.slice :=
  isMixedLaw_comp_rho _ D.zeroTerm_rho_kAdelic D.zeroTerm_rho_iAdelic

end New.Space.Splitting

namespace New.Space

/-! ## Zero terms in stages and independence of the splitting -/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space.Splitting

variable {E n n₀ p n₁ q : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} [Fintype n₀] [DecidableEq n₀] {s₀ : n₀ → ℤˣ}
  (V : Space E n s) (V₀ : Space E n₀ s₀) [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q]
  {s₁ : n₁ → ℤˣ} {V₁ : Space E n₁ s₁}

/-- The rational map of a matrix i carries the frame x₀⁻¹k of V₀, for a rational matrix k, to the
frame x⁻¹(ik) of V, where x and x₀ are the points of V and V₀. -/
@[simp]
lemma ratMap_mul_toAdele (i : Matrix n n₀ E) (k : Matrix n₀ p E) :
    V.ratMap V₀ i * (V₀.x⁻¹.val * k.map toAdele) = V.x⁻¹.val * (i * k).map toAdele := by
  simp [ratMap, Matrix.mul_assoc]

end New.Space

namespace New.Space.Splitting

/-!
## Vacua and named finite data in the mixed model at adapted points

This section treats any family `T` of maps that obeys the law of a mixed Schrödinger model of a
splitting `V = l Eᵖ ⊕ V₀ ⊕ k Eᵖ` (`New.Space.Splitting.IsMixedLaw`), at a point `g` adapted to `t`
(`New.Space.Splitting.IsAdapted`). The slices `New.Space.Splitting.slice` are such a family.

* `New.Space.Splitting.IsAdapted.omega_projOn_adelic_of_isMixedLaw`: the values of `T` on a
  vector that is a vacuum above a set `S` of finite places and its conjugate.
* `New.Space.Splitting.IsAdapted.exists_omega_vacElem_of_isMixedLaw`: the law determines the values
  of `T` on ω(g) vac up to a constant.
* `New.Space.Splitting.IsAdapted.omega_schrodingerOp_of_isMixedLaw`: the datum named by `Ψ` becomes
  the datum named by the partial Fourier transform `New.Space.Splitting.sliceDatum` of `Ψ`.

`S.conjClosure` is the union of `S` and its conjugate, `idem S • x` the part of `x` above `S`,
`New.integralBox n S` the vectors integral on `S`, `New.finVec x` the adelic vector `(0, α x)`,
and `half` the finite adele `1/2`.
-/

section MixedModelNames

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.stdLattice _root_.Prod _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.IsIntMatrix _root_.RingHom _root_.Complex _root_.GRHReadable.New.Fock

variable {E n n₀ p : Type*} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s₀ : n₀ → ℤˣ}
  {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) (S : Set (FinPlace E)) (g : G E s)
  (t : GL p (𝔸 E)) (Ψ : (n → 𝔸f E) → ℂ) (a : p → 𝔸f E) (w : n₀ → 𝔸f E) (b : p → 𝔸f E)

/-- The finite adelic vector g⁻¹(l t*⁻¹a + ιw + ktb), formed with the finite parts of the
matrices g⁻¹l t*⁻¹, g⁻¹ι and g⁻¹kt. -/
def finFrameVector : n → 𝔸f E := (D.frameAt g t).map Prod.snd *ᵥ (a ⊕ᵥ b ⊕ᵥ w)

/-! ### Coordinates in the frame at `g` -/

omit [WeilData E] in
@[local simp]
lemma smul_finFrameVector (c : 𝔸f E) :
    c • D.finFrameVector g t a w b = D.finFrameVector g t (c • a) (c • w) (c • b) := by
  simp [finFrameVector, frameAt, G.adeleMatrix, fromCols_map, mulVec_smul]

omit [WeilData E] in
/-- The adjoint of the frame recovers the three parts, with those along `l` and `k` exchanged. -/
lemma adjoint_mulVec_finFrameVector :
    ((D.frameAt g t).map Prod.snd)ᴴ *ᵥ D.finFrameVector g t a w b = b ⊕ᵥ a ⊕ᵥ w := by
  -- The standard form is the identity at the finite places, so it may be inserted; the adjoint
  -- of the frame times the frame is then the finite part of the Gram matrix `gram_frameAt`.
  have adj_eq : ((D.frameAt g t).map snd)ᴴ = ((D.frameAt g t)ᴴ * stdForm E s).map snd :=
    Matrix.ext (by simp [stdForm])
  have h_gram : ((D.frameAt g t).map snd)ᴴ * (D.frameAt g t).map snd =
      (fromBlocks (fromBlocks 0 1 1 0) 0 0 (stdForm E s₀)).map snd := by
    rw [adj_eq, ← coe_snd, ← Matrix.map_mul, gram_frameAt]
  rw [finFrameVector, mulVec_mulVec, h_gram]
  -- That Gram matrix swaps the first two blocks and fixes the third.
  simp [stdForm, fromBlocks_map, fromBlocks_mulVec]

omit [WeilData E] in
/-- The hermitian product in the frame: the parts along `l` and `k` pair with each other. -/
@[local simp]
lemma star_dot_finFrameVector (a' : p → 𝔸f E) (w' : n₀ → 𝔸f E) (b' : p → 𝔸f E) :
    star (D.finFrameVector g t a w b) ⬝ᵥ D.finFrameVector g t a' w' b' =
      star a ⬝ᵥ b' + star b ⬝ᵥ a' + star w ⬝ᵥ w' := by
  rw [finFrameVector, star_mulVec_dotProduct, adjoint_mulVec_finFrameVector]
  simp [dotProduct]

omit [WeilData E] in
/-- In an adapted frame, a vector is integral on `S` if and only if its three parts are. Here `g` is
adapted to `t` when the frame matrix g⁻¹(l t*⁻¹, kt, ι) has orthonormal columns at the infinite
places and integral finite entries. -/
lemma IsAdapted.finFrameVector_mem_integralBox {D : V.Splitting V₀ p} {g : G E s}
    {t : GL p (𝔸 E)} (a : p → 𝔸f E) (w : n₀ → 𝔸f E) (b : p → 𝔸f E) (hg : D.IsAdapted g t)
    (S : Set (FinPlace E)) :
    D.finFrameVector g t a w b ∈ integralBox n S ↔
      a ∈ integralBox p S ∧ w ∈ integralBox n₀ S ∧ b ∈ integralBox p S := by
  obtain ⟨-, frame_int⟩ : _ ∧ IsIntMatrix (Ô E) ((D.frameAt g t).map snd) := hg
  suffices (∀ i, D.finFrameVector g t (idem S • a) (idem S • w) (idem S • b) i ∈ Ô E) ↔
      ∀ i, (idem S • b ⊕ᵥ idem S • a ⊕ᵥ idem S • w) i ∈ Ô E by
    simpa [mem_stdLattice, integralBox, and_comm, and_left_comm] using this
  refine ⟨fun h_int ↦ ?_, fun h_int ↦ frame_int.mulVec (by simp_all [intVectors])⟩
  -- The adjoint recovers the three parts, so they are integral.
  simpa [↓adjoint_mulVec_finFrameVector, intVectors] using
    frame_int.conjTranspose.mulVec h_int

/-! ### The law at the finite places -/

universe u_1 u_2 u_3 u_4

/-- The law of the mixed model for the translation by a finite vector with parts `a`, `w`, `b`:
`a` shifts the point `x`, `w` translates the value, and `b` gives the factor
`selfDualAddChar E (½ bᴴ (2 x + a))`. -/
lemma IsMixedLaw.apply_omega_rho_finFrameVector
    {E : Type u_1} {n : Type u_3} {n₀ : Type u_2} {p : Type u_4} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} [Fintype n₀] [DecidableEq n₀] [Fintype p]
    [DecidableEq p] {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p}
    {g : G E s} {t : GL p (𝔸 E)} (a : p → 𝔸f E) (w : n₀ → 𝔸f E) (b : p → 𝔸f E)
    {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀} (hT : D.IsMixedLaw T) (x : p → 𝔸f E) (f : 𝒮 V) :
    T (t.val⁻¹ᴴ *ᵥ finVec x) (V.ω g (V.ϱ (finVec (D.finFrameVector g t a w b)) f)) =
      selfDualAddChar E (half * star b ⬝ᵥ (x + (x + a))) •
        V₀.ϱ (finVec w) (T (t.val⁻¹ᴴ *ᵥ finVec (x + a)) (V.ω g f)) := by
  -- Move the translation past `V.ω g` and apply the law; `lCoord`, `kCoord`, `iCoord` read off
  -- `t⁻¹ᴴ a`, `t b`, `w`.
  set v : n → 𝔸 E := g.adeleMatrix *ᵥ D.frameAt g t *ᵥ finVec (a ⊕ᵥ b ⊕ᵥ w) with hv
  have h_split : finVec (a ⊕ᵥ b ⊕ᵥ w) = finVec a ⊕ᵥ finVec b ⊕ᵥ finVec w := by
    ext1 ((i | i) | i) <;> rfl
  obtain ⟨h_l, h_k, h_i⟩ : D.lCoord *ᵥ v = t.val⁻¹ᴴ *ᵥ finVec a ∧
      D.kCoord *ᵥ v = t.val *ᵥ finVec b ∧ D.iCoord *ᵥ v = finVec w := by
    simp [hv, h_split, frameAt, G.adeleMatrix, mulVec_add, ← Matrix.mul_assoc]
  have h_add : finVec (x + a) = finVec x + finVec a := by simp [finVec, funext_iff, mul_add]
  -- `finVec` scales by `α`, so `stdAddChar` with the factor `j / 2` becomes `selfDualAddChar` with
  -- `half`.
  have h_char (z : p → 𝔸f E) :
      (stdAddChar E (toAdele (WeilData.j / 2 : E) * star (finVec b) ⬝ᵥ finVec z) : ℂ) =
        selfDualAddChar E (half * star b ⬝ᵥ z) := by
    simp [finVec, stdAddChar, selfDualAddChar_apply, half, dotProduct, mul_sum, fst_sum, snd_sum]
    grind
  have h_phase :
      (adelicHeisenberg E 1).β (t.val⁻¹ᴴ *ᵥ finVec x +
        (t.val⁻¹ᴴ *ᵥ finVec x + t.val⁻¹ᴴ *ᵥ finVec a))
          (t.val *ᵥ finVec b) = selfDualAddChar E (half * star b ⬝ᵥ (x + (x + a))) := by
    simp [dotProduct_mulVec, adelicHeisenberg, star_mulVec, ← conjTranspose_mul, mul_add,
      ← mulVec_add, AddChar.map_add_eq_mul, h_char]
  rw [finFrameVector, ← mulVec_finVec, omega_rho, hT, h_l, h_k, h_i, h_phase, h_add, mulVec_add]

/-- Let `P = V.projOn S` be the projection on the vacua above `S ∪ S̄` (the mean of the finite
Heisenberg operators over `Ô^n` above `S ∪ S̄`, with `S̄` the set of conjugate places), let `T` obey
the law of a mixed model, and let `g` be adapted to `t`. Then the value of `ω(g) P f` at the finite
point `x` vanishes unless `x` is integral on `S ∪ S̄`, and then it is `V₀.projOn S` applied to the
value at the part of `x` off `S ∪ S̄`. The value at a finite point `x` means the value of `T` at
`t⁻¹ᴴ (α x)`, with `α` the finite idele of the Weil data. -/
lemma IsAdapted.omega_projOn_of_isMixedLaw
    {E : Type u_1} {n : Type u_3} {n₀ : Type u_2} {p : Type u_4} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} [Fintype n₀] [DecidableEq n₀] [Fintype p]
    [DecidableEq p] {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p}
    {S : Set (FinPlace E)} {g : G E s} {t : GL p (𝔸 E)} {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀}
    (hg : D.IsAdapted g t) (hT : D.IsMixedLaw T) (x : p → 𝔸f E) (f : 𝒮 V) :
    T (t.val⁻¹ᴴ *ᵥ finVec x) (V.ω g (V.projOn S f)) =
      boxIndicator p S.conjClosure x •
        V₀.projOn S (T (t.val⁻¹ᴴ *ᵥ finVec (idem S.conjClosureᶜ • x)) (V.ω g (V.projOn S f))) := by
  -- `projOn S f` is fixed by translation by the `S.conjClosure`-part of a vector integral on
  -- `S.conjClosure`.
  have h_fix (a : p → 𝔸f E) (w : n₀ → 𝔸f E) (b : p → 𝔸f E)
      (h_int : a ∈ integralBox p S.conjClosure ∧ w ∈ integralBox n₀ S.conjClosure ∧
        b ∈ integralBox p S.conjClosure) :
      V.finHeisenbergOp (idem S.conjClosure • idem S.conjClosure • D.finFrameVector g t a w b)
        (V.projOn S f) = V.projOn S f :=
    V.finHeisenbergOp_projOn ((hg.finFrameVector_mem_integralBox a w b _).2 h_int) f
  simp only [boxIndicator, ite_smul, one_smul, zero_smul]
  split_ifs with hx
  · -- Translating by `(-x, y, 0)` removes the part of `x` on `S.conjClosure` and acts on the value
    -- by `y`. The mean over `y` is the projection.
    have h_translate (y : n₀ → 𝔸f E) (hy : y ∈ stdLattice E n₀) :
        T (t.val⁻¹ᴴ *ᵥ finVec x) (V.ω g (V.projOn S f)) = V₀.finHeisenbergOp
          (idem S.conjClosure • y)
          (T (t.val⁻¹ᴴ *ᵥ finVec (idem S.conjClosureᶜ • x)) (V.ω g (V.projOn S f))) := by
      nth_rw 1 [← h_fix (-x) y 0 (by simp_all [integralBox, smul_mem_stdLattice])]
      simp [hT.apply_omega_rho_finFrameVector, ↓idem_compl, finHeisenbergOp, semichar,
        idem_mul_self,
        sub_smul, smul_smul, ← sub_eq_add_neg]
    exact (V₀.map_projOn_eq_const 1 fun y hy ↦ (h_translate y hy).symm).symm
  · -- Translating by `(0, 0, b)` multiplies the value by a character in `b`; if the value were not
    -- zero, the character would be trivial and `x` integral on `S.conjClosure`.
    have h_character (b : p → 𝔸f E) (hb : b ∈ stdLattice E p) :
        T (t.val⁻¹ᴴ *ᵥ finVec x) (V.ω g (V.projOn S f)) =
          (selfDualAddChar E (idem S.conjClosure * star b ⬝ᵥ x) : ℂ) •
            T (t.val⁻¹ᴴ *ᵥ finVec x) (V.ω g (V.projOn S f)) := by
      have h_half : half * idem S.conjClosure * star b ⬝ᵥ x +
          half * idem S.conjClosure * star b ⬝ᵥ x = idem S.conjClosure * star b ⬝ᵥ x := by grind
      nth_rw 1 [← h_fix 0 0 b (by simp_all [integralBox, smul_mem_stdLattice])]
      simp [hT.apply_omega_rho_finFrameVector, finHeisenbergOp, semichar, smul_smul, idem_mul_self,
        mul_add, ← mul_assoc, h_half]
    by_contra h_ne
    refine hx (mem_stdLattice_iff_selfDualAddChar.2 fun b hb ↦ smul_left_injective ℂ h_ne ?_)
    simpa using (h_character b hb).symm

/-- Let `D` split `V` as `V₀ ⊥ (l E^p ⊕ k E^p)` via `ι`, let `g` be adapted to `t`
(`g⁻¹ (l (t⁻¹)ᴴ, k t, ι)` has orthonormal columns at every infinite place and integral finite
entries), and let `T` obey the mixed-model law `T x (ϱ y f) = β (2 x + a) b • ϱ w (T (x + a) f)` for
`y = l a + ι w + k b`. Then there is a constant `c` (possibly zero) such that for every adelic `x`,
`T x (ω(g) vacElem)` is `c * ‖vacuumFn (tᴴ x)‖ ^ 2` times the vacuum `vacElem` of `V₀`. Here
`vacElem` is the vacuum of `V` (Gaussian times twisted lattice indicator), and `vacuumFn y` is
`exp(−π ∑ Im(τȷ)|y_{i,τ}|²)` times `ψ_f(½c₀ȷ y_f*y_f)` when the finite part `y_f` lies in `αÔ^p`,
and `0` otherwise. -/
lemma IsAdapted.exists_omega_vacElem_of_isMixedLaw {E : Type u_1} {n : Type u_3} {n₀ : Type u_2}
    {p : Type u_4} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s₀ : n₀ → ℤˣ} {V : Space E n s}
    {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} {g : G E s} {t : GL p (𝔸 E)}
    {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀} (h_adapted : D.IsAdapted g t) (hT : D.IsMixedLaw T) :
    ∃ c : ℂ, ∀ x : p → 𝔸 E,
      T x (V.ω g V.vacElem) = (c * ‖vacuumFn (t.valᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem := by
  -- Split `t.1ᴴ *ᵥ x` into a real part `a` and a finite part `z`. The real part contributes the
  -- Gaussian `exp (-|a|²)`, the finite part the indicator of the lattice, and the two vacuum
  -- projections together project onto the line of the vacuum.
  let u : 𝒮 V := V.ω g V.vacElem
  refine ⟨V₀.dataInner V₀.vacElem (T 0 u), fun x ↦ ?_⟩
  obtain ⟨⟨a, z⟩, haz⟩ := (adelicSum E 1).equiv.surjective (t.1ᴴ *ᵥ x)
  have h_sum : realVec a + finVec z = t.1ᴴ *ᵥ x := by simpa [realVec, finVec, funext_iff] using! haz
  have h_split : t.1⁻¹ᴴ *ᵥ realVec a + t.1⁻¹ᴴ *ᵥ finVec z = x := by
    simp [h_sum, ← mulVec_add, ← conjTranspose_mul]
  -- The vector `D.finFrameVector g t z 0 0` lies in the first block of the frame, spanned by the
  -- columns of g⁻¹ `D.l` t*⁻¹. By the law, the finite Heisenberg operator along it translates the
  -- argument of `T`.
  have h_shift (y : p → 𝔸 E) :
      T y (V.ω g (V.projReal (V.finHeisenbergOp (D.finFrameVector g t z 0 0) V.vacElem))) =
      T (y + t.1⁻¹ᴴ *ᵥ finVec z) u := by
    simp [u, hT, ↓integrated_finHeisenbergOp, finFrameVector, ↓star_dot_finFrameVector, omega_rho,
      finHeisenbergOp,
      semichar, frameAt, G.adeleMatrix, fromCols_map, ← mulVec_finVec]
  -- Real part: `omega_projReal_of_isMixedLaw` gives the Gaussian factor and the real vacuum
  -- projection.
  have h_real : T x u = exp (-(star a ⬝ᵥ a)) • V₀.projReal (T (t.1⁻¹ᴴ *ᵥ finVec z) u) := by
    rw [← h_split, ← h_shift, h_adapted.omega_projReal_of_isMixedLaw hT, h_shift, zero_add]
  -- Finite part: `omega_projOn_of_isMixedLaw` at all finite places gives the indicator of
  -- integrality.
  have h_fin : T (t.1⁻¹ᴴ *ᵥ finVec z) u =
      boxIndicator p (⊤ : Set (FinPlace E)).conjClosure z • V₀.projOn ⊤ (T 0 u) := by
    simpa [u, ↓idem_compl] using h_adapted.omega_projOn_of_isMixedLaw hT z V.vacElem (S := ⊤)
  -- The two projections together land on the line of the vacuum; the vacuum function at
  -- `t.1ᴴ *ᵥ x` is the product of its real and finite factors.
  have h_line : V₀.projReal (V₀.projOn Set.univ (T 0 u)) =
      V₀.dataInner V₀.vacElem (T 0 u) • V₀.vacElem := by
    simp [← dataInner_vacElem_smul_vacElem]
  rw [h_real, h_fin, ← haz, (adelicSum E 1).vac_equiv]
  by_cases hz : z ∈ stdLattice E p
  · simp [hz, stdLattice.finVac, sq, star_dotProduct_self_eq_sum, realVac, mul_comm (exp _),
    mul_assoc,
      integralBox, h_line, smul_smul, norm_exp, ← exp_add]
  · simp [hz, stdLattice.finVac, integralBox]

end MixedModelNames

/-!
## Sums over rational points, θ as a sum of slices, and the slices of the vacuum

* `New.Space.Splitting.exists_tsum_slice_le`: a bound on `∑_ξ ‖f[φ ξ]‖` along any additive map
  `φ`. The bound is `#(φ⁻¹B) · M · ‖f‖`, with a compact `B` and a constant `M` that are independent
  of `φ` and `f`; it may be infinite.
-/

end New.Space.Splitting

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.ThetaInvariance
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Mixed model of the Weil representation: Levi intertwining and invariance of θ

This file proves that the slice map x ↦ f[x] = `D.slice x f` of a splitting `D` is continuous and
integrable on `𝔸^p`. Take `g` with `g k = k a`, `a ∈ GL_p(𝔸)`, acting as `g₀` on `V₀`. Then ev
ω(g) = χ_𝔸(det a)⁻¹ ω(g₀) ev, where ev is the zero term and χ_𝔸 = `New.chiAdelic`. The file then
proves that θ is invariant under the rational unitary group. When `V₀` is zero, the function
x ↦ f[x] plays the part of a vector of the Schrödinger model on `𝔸^p`; this identification is not
stated here, and the space L²(𝔸^p) is not used.

## Main definitions and results

* `New.Space.Splitting.zeroTerm_omega_levi`: on the Levi subgroup, ev ω(g) = χ_𝔸(det a)⁻¹ ω(g₀) ev.
  The modulus of the scalar comes from `New.Space.Splitting.integral_dataInner_slice`. Its phase
  comes from `New.Space.Splitting.exists_hyperbolic_levi_multiplier_nonneg`.
* `New.Space.theta_omega_ratEmbed`: θ is invariant under the rational unitary group, acting through
  `New.Space.ratEmbed` and `New.Space.ω`. On a split space two opposite parabolic subgroups fix θ
  and generate the group (`New.Space.theta_omega_ratEmbed_of_splitting`). The general case follows
  by doubling: `V ⊕ V⁻` is split, and `γ` acts on it as `(γ, 1)`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.Splitting`: A decomposition V = (lE^p ⊕ kE^p) ⊥ ιV₀ over E: isotropic frames l, k with
  l*Jk = 1, an isometry ι from V₀ orthogonal to both, and rk V = rk V₀ + 2p.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.
* `New.Space.Splitting.zeroTerm`, `New.Space.Splitting.slice` (in `Lib.Weil.MixedModel.ZeroTerm`):
  the zero term ev : 𝒮 V → 𝒮 V₀, the integral of `f (ι y + k b)` over `b ∈ 𝔸^p`, and the slice
  f[x] = ev(ϱ(l x) f).

## Relation to the literature

Known result: Schrödinger and mixed models of the Weil representation and the action of parabolic
subgroups. Here the groups are adelic unitary groups of spaces `New.Space` over a CM field with
`New.WeilData`, and the vectors have integrable coefficients instead of being Schwartz functions.
The representation is normalised by its vacuum coefficient, so the formulas for the parabolic
subgroup are proved rather than taken as the definition. Source: C. Mœglin, M.-F. Vignéras, J.-L.
Waldspurger, Correspondances de Howe sur un corps p-adique, LNM 1291, 1987; S. Kudla, Splitting
metaplectic covers of dual reductive pairs, Israel J. Math. 87 (1994) 361–401; A. Weil, Acta Math.
111 (1964) n° 16–19, 41.

Known result: Adelic Weil representation of a unitary group and the invariant theta functional. Here
the CM fields have enough roots of unity and carry a splitting character and a self-dual rank-one
lattice, and the Weil representation is built without a polarisation. Vectors are integrable
coefficients against a vacuum, the splitting is fixed by the vacuum coefficient, and the sign of the
finite cocycle comes from a congruence modulo 4. Source: A. Weil, Sur certains groupes d'opérateurs
unitaires, Acta Math. 111 (1964), n° 16-19 Thm 4, n° 41 Thm 6; S. Kudla, Splitting metaplectic
covers of dual reductive pairs, Israel J. Math. 87 (1994) 361-401; H. Reiter, Metaplectic Groups and
Segal Algebras, LNM 1382 (1989) (space of data, after H. Feichtinger, On a new Segal algebra,
Monatsh. Math. 92 (1981)); E. Zelenov, p-adic Heisenberg group and Maslov index, Comm. Math. Phys.
155 (1993) 489-502, Prop. 4 (cocycle of three lattices); Robinson and Rawnsley, Mem. AMS 410 (1989)
(real normalisation).
-/

noncomputable section

namespace New.Space.Splitting

/-!
## Continuity and integrability of x ↦ f[x]

Integrability follows from the bound `New.Space.Splitting.tsum_enorm_slice_le` on sums over
`E^p` and from compactness of `𝔸^p / E^p`.
-/

section MixedModelIntegrable

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Equiv

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {n₀ p : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p)

/-- For a Witt decomposition `D` of `V` as `(l E^p ⊕ k E^p) ⊥ ι V₀` over a CM field `E` with Weil
data, and any `f` in 𝒮(V), the slice `x ↦ D.slice x f` is a continuous map from 𝔸^p to 𝒮(V₀) with
its own topology. Here `D.slice x f` is the mixed-model value, namely the zero term along `k` of
`ϱ(l x) f`. -/
@[fun_prop]
lemma continuous_slice (f : 𝒮 V) : Continuous fun x : p → 𝔸 E ↦ D.slice x f := by
  change Continuous fun x : p → 𝔸 E ↦ D.zeroTerm (V.ϱ (D.lAdelic.mulVec x) f)
  fun_prop

end MixedModelIntegrable

/-!
## Intertwining on the parabolic subgroup

The zero term ev = `New.Space.Splitting.zeroTerm` : 𝒮 V → 𝒮 V₀ is taken along the isotropic frame
`k` of a splitting.

`New.weilMultiplier` is the multiplier Δ in the definition of `ω`. `dataInner` is the scalar product
on `𝒮`.
-/

open _root_.GRHReadable.New.Exchange _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Fock _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.G _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.New.Heisenberg.IsVacuum

end New.Space.Splitting

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.Grading
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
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

section Grading

open _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {R X X' ι ι' : Type*} {s s' : ℕ} [CommRing R]
  {E : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  (e' : X' ⊕ Fin s' ≃ ι') (e : X ⊕ Fin s ≃ ι) {ε : ι → ℤˣ} {N : E} (V : Space E ι ε)

/-- The block diagonal matrix with block A from X to X' and block B from string to string,
reindexed along e and e'. -/
abbrev gradedBlocks (A : Matrix X' X R) (B : Matrix (Fin s') (Fin s) R) : Matrix ι' ι R :=
  (fromBlocks (α := R) A 0 0 B).submatrix e'.symm e.symm

/-- The Gram matrix of X plus a string of length s: identity on X; string vectors a, b with
a + b = s − 1 pair to 1, or to −N if a = b. -/
def gradedGram (N : R) : Matrix ι ι R :=
  gradedBlocks e e 1 (of fun a b : Fin s ↦ if a = b.rev then (if a = b then -N else 1) else 0)

/-- For a space (J, x) and g in G, the adelic matrix x g x⁻¹ of g in rational coordinates. This is
the matrix of an element of U(J)(𝔸), and it is multiplicative in g. -/
def Space.ratCoordMatrix : G E ε →* Matrix ι ι (𝔸 E) where
  toFun g := V.toRatCoords g
  map_one' := by simp
  map_mul' := by simp

/-- A presentation of `V` as `X ⊕ J_s`: an indexing of the basis by `X` and a string of `s` vectors
for which the Gram matrix is `New.gradedGram`, with `N = N̄ ≠ 0`. It also carries a constant
`c = genericConst`, with `c = c̄ ≠ 0` in `E`, for the generic character. Certain multiples of the
string vectors, defined in `Lib.Weil.Periods.StringPowers`, are the vectors `𝔢 ^ i`, which pair to
`-N` for opposite grades. -/
structure Grading (N : E) (X : Type _) [DecidableEq X] (s : ℕ) where
  /-- The splitting of the basis of `V` into `X`, of grade 0, and a string of `s` vectors. -/
  indexEquiv : X ⊕ Fin s ≃ ι
  /-- The Gram matrix is 1 on `X`; vector i of the string pairs only with vector s - 1 - i, to 1,
  but to -N if it is the middle vector. -/
  gram_eq : V.J = gradedGram indexEquiv N
  /-- `N` is nonzero and fixed by complex conjugation. -/
  N_ne_zero_and_star_eq : N ≠ 0 ∧ star N = N
  /-- The constant of the generic character, nonzero and fixed by complex conjugation. -/
  genericConst : {genericConst : E // genericConst ≠ 0 ∧ star genericConst = genericConst}

namespace Grading

variable {V} (Y : Grading V N X s)

/-- The grade of a basis index of X plus a string of length s: 0 on X, and s − 1 − 2i on the
i-th string vector. -/
@[local simp]
def gradeOf (i : ι) : ℤ :=
  (Y.indexEquiv.symm i).elim (0 : X → ℤ) fun a : Fin s ↦ s - 1 - 2 * (a : ℕ)

omit [Fintype X] in
@[simp]
lemma gradeOf_inl (a : X) : Y.gradeOf (Y.indexEquiv (Sum.inl a)) = 0 := by simp

omit [Fintype X] in
/-- For a grading `Y` of `V`, which indexes the basis of `V` by `X` together with a string of `s`
vectors, the `a`-th string vector (the basis index `Y.indexEquiv (Sum.inr a)`) has grade
`s - 1 - 2 * a`. -/
@[simp]
lemma gradeOf_inr (a : Fin s) : Y.gradeOf (Y.indexEquiv (Sum.inr a)) = s - 1 - 2 * a := by simp

/-- The unipotent subgroup of the g in G whose matrix in rational coordinates, minus 1, strictly
raises grades. -/
def unipotent : Subgroup (G E ε) :=
  (unitriangular (fun i ↦ -Y.gradeOf i) (𝔸 E)).comap V.ratCoordMatrix.toHomUnits

/-- The homomorphism from the adelic unitary group of the standard definite space on X to that
of V, acting on X and fixing the string vectors. -/
def inclX : G E (1 : X → ℤˣ) →* G E ε :=
  ((U.reindex Y.indexEquiv (by
        -- The Gram matrix in the adeles is block diagonal with the standard form on X; the block of
        -- the string is found by unification. The rewrite has to unfold `gradedGram`, hence `erw`.
        erw [Y.gram_eq, ← submatrix_map]
        aesop (add simp fromBlocks_map))).trans V.toRatCoords.symm).toMonoidHom.comp
    ((U.sum rfl).comp ((G.toUnitary (s := 1)).toMonoidHom.prod 1))

/-- In rational coordinates, `Y.inclX h` is block diagonal: the matrix of `h` on `X` and the
identity on the string. -/
lemma ratCoordMatrix_inclX (h : G E 1) :
    V.ratCoordMatrix (Y.inclX h) = gradedBlocks Y.indexEquiv Y.indexEquiv h.adeleMatrix 1 := by
  simp [Space.ratCoordMatrix, inclX, U.reindex, U.sum, blockGL, G.toUnitary, G.adeleMatrix]

/-- The Bessel (Fourier–Jacobi) subgroup: the `g` whose matrix in rational coordinates sends each
string vector of weight `≥ 0` to itself plus a combination of string vectors of higher weight.
In the column `k` of such a vector, the entries in the rows `i` of weight at most that of `k` are
those of the identity matrix. -/
def besselGroup : Subgroup (G E ε) :=
  Subgroup.comap V.ratCoordMatrix.toHomUnits <| agreeWithOneOn
    (fun i k : ι ↦ (Y.indexEquiv.symm k).isRight ∧ 0 ≤ Y.gradeOf k ∧ Y.gradeOf i ≤ Y.gradeOf k)
    (𝔸 E) <| by
      -- Given a prescribed entry `(i, j)` and any `k`, one of `(i, k)` and `(k, j)` is prescribed:
      -- `(k, j)` if the weight of `k` is at most that of `j`, and `(i, k)` otherwise.
      intro i k j ⟨hj_string, hj_nonneg, hij⟩
      obtain hkj | hjk := le_or_gt (Y.gradeOf k) (Y.gradeOf j)
      · exact .inr ⟨hj_string, hj_nonneg, hkj⟩
      · refine .inl ⟨?_, hj_nonneg.trans hjk.le, hij.trans hjk.le⟩
        -- The weight of `k` is positive, while the vectors of `X` have weight `0`.
        have hk_pos : 0 < Y.gradeOf k := hj_nonneg.trans_lt hjk
        cases hk : Y.indexEquiv.symm k <;> simp_all

omit [Fintype X] in
/-- An element `g` lies in the Bessel subgroup if and only if its matrix in rational coordinates
agrees with the identity at every entry (i, k) with k a string index of grade ≥ 0 and grade(i) at
most grade(k). -/
lemma mem_besselGroup {g : G E ε} :
    g ∈ Y.besselGroup ↔
      ∀ i k : ι, (Y.indexEquiv.symm k).isRight → 0 ≤ Y.gradeOf k → Y.gradeOf i ≤ Y.gradeOf k →
        V.ratCoordMatrix g i k = (1 : Matrix ι ι (𝔸 E)) i k := by
  -- `gradeOf` is a local simp lemma, which would unfold the grades on one side only.
  simp [besselGroup, -gradeOf]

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

/-- The matrix x raises weights by at least d: x_{ba} = 0 whenever w'(b) < w(a) + d. -/
def HasDegreeGe {R ι ι' : Type*} [Zero R] (w' : ι' → ℤ) (w : ι → ℤ) (d : ℤ)
    (x : Matrix ι' ι R) : Prop :=
  ∀ (b : ι') (a : ι), w' b < w a + d → x b a = 0

@[fun_prop]
lemma Space.isEmbedding_ratCoordMatrix : Topology.IsEmbedding V.ratCoordMatrix := by
  -- The map is `G.adeleMatrix` followed by conjugation with the point `V.x`.
  change Topology.IsEmbedding ((ConjAct.toConjAct V.x • ·) ∘ fun g : G E ε ↦ g.adeleMatrix)
  exact (isHomeomorph_smul _).isEmbedding.comp G.isClosedEmbedding_adeleMatrix.toIsEmbedding

@[simp]
lemma ratCoordMatrix_stdSpace (g : G E (1 : X → ℤˣ)) :
    (stdSpace E X).ratCoordMatrix g = g.adeleMatrix := by
  -- The point of the standard space is the identity.
  show (1 : Matrix X X (𝔸 E)) * g.adeleMatrix * 1 = g.adeleMatrix
  rw [one_mul, mul_one]

namespace Grading

/-! ### The unipotent and Bessel subgroups -/

omit [Fintype X] in
/-- For a grading `Y` presenting the hermitian space `V` over the CM field `E` as `X ⊕ J_s`, an
element `g` of the adelic unitary group of `V` lies in `Y.unipotent` iff its matrix in rational
coordinates minus 1 raises grades by at least 1. That is, its (b, a) entry vanishes whenever
`Y.gradeOf b < Y.gradeOf a + 1`, where the grade is 0 on `X` and s − 1 − 2i on the i-th string
vector. -/
@[simp]
lemma mem_unipotent {g : G E ε} :
    g ∈ Y.unipotent ↔ HasDegreeGe Y.gradeOf Y.gradeOf 1 (V.ratCoordMatrix g - 1) := by
  simp [unipotent, HasDegreeGe, sub_eq_zero]

omit [Fintype X] in
/-- Membership in the Bessel subgroup, by the vanishing of entries of `g - 1`. The vectors of `X`
have weight `0`, so the first condition selects the string vectors of weight `≥ 0`. -/
@[local simp] lemma mem_besselGroup_iff_sub_one {g : G E ε} :
    g ∈ Y.besselGroup ↔
      ∀ i k : ι, (if (Y.indexEquiv.symm k).isRight then 0 else 1) ≤ Y.gradeOf k →
        Y.gradeOf i ≤ Y.gradeOf k → (V.ratCoordMatrix g - 1) i k = 0 := by
  simp [Y.mem_besselGroup, reindex_equiv Y.indexEquiv, sub_eq_zero]

@[fun_prop]
lemma continuous_inclX : Continuous Y.inclX := by
  refine V.isEmbedding_ratCoordMatrix.continuous_iff.2 ?_
  simp only [Function.comp_def, ratCoordMatrix_inclX]
  fun_prop

end Grading

end New

/-!
## The map T, the shift and the string reversal

* `New.Grading.stringReversal`: the involution of the indices that fixes `X` and reverses the
  string.
-/

namespace New.Grading

variable {E ι ι' X X' : Type} [DecidableEq X] [DecidableEq X'] [Field E] [CMType E] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {s s' : ℕ} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {N : E}
  {V : Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s) (Y' : Grading V' N X' s')
  (d : ι' → ℤ)

/-- The involution of the basis indices of V that fixes the indices of X and exchanges the
string vectors i and s − 1 − i. -/
def stringReversal (i : ι) : ι := Y.indexEquiv ((Y.indexEquiv.symm i).map id Fin.rev)

end New.Grading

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

/-- The adjoint J⁻¹yᴴJ' of an adelic map y from the space with Gram matrix J to the space with
Gram matrix J'. -/
noncomputable def Space.formAdjoint (y : Matrix ι' ι (𝔸 E)) : Matrix ι ι' (𝔸 E) :=
  V.J⁻¹.map toAdele * yᴴ * V'.J.map toAdele

/-- The adjoint of `g y` is the adjoint of `y` times `g⁻¹`, because `g` preserves the form. -/
lemma Space.formAdjoint_ratCoordMatrix_mul (g : G E ε) (y : Matrix ι ι' (𝔸 E)) :
    V'.formAdjoint V (V.ratCoordMatrix g * y) = V'.formAdjoint V y * V.ratCoordMatrix g⁻¹ := by
  simp [ratCoordMatrix, ← U.form_mul_inv_eq, formAdjoint, Matrix.mul_assoc]

variable {V : Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s) (Y' : Grading V' N X' s')

namespace Grading

omit [Fintype X] in
@[simp]
lemma gradeOf_stringReversal : ∀ i : ι, Y.gradeOf (Y.stringReversal i) = -Y.gradeOf i := by
  simp +arith [reindex_equiv Y.indexEquiv, stringReversal]

/-- For the graded Gram matrix `Gr` over `E` with any constant `M`, a ring homomorphism
`f : E →+* R` and a matrix `A` over `R`, the entry (i, p) of f(Gr) times `A` is
f(Gr(i, σi)) · A(σi, p), where σ is the dual index `New.Grading.stringReversal`. -/
lemma map_gradedGram_mul_apply {R κ : Type} {M : E} [CommRing R] (f : E →+* R) (A : Matrix ι κ R) :
    ∀ (i : ι) (p : κ), ((gradedGram Y.indexEquiv M).map f * A) i p =
      f (gradedGram Y.indexEquiv M i (Y.stringReversal i)) * A (Y.stringReversal i) p := by
  simp [gradedGram, mul_apply, reindex_equiv Y.indexEquiv, apply_ite f, ← Fin.rev_eq_iff,
    stringReversal, Matrix.one_apply]

/-- The entry a of the row vector y J is y(σa) J(σa, a), with σ the dual index
`New.Grading.stringReversal`. -/
lemma vecMul_J_apply (y : ι → 𝔸 E) :
    ∀ a : ι, (y ᵥ* V.J.map toAdele) a =
      y (Y.stringReversal a) * gradedGram Y.indexEquiv N (Y.stringReversal a) a := by
  -- Column `a` of the Gram matrix has its only nonzero entry at the dual index.
  simp [Y.gram_eq, gradedGram, vecMul_apply_eq_sum, reindex_equiv Y.indexEquiv, apply_ite toAdele,
    stringReversal, Matrix.one_apply]

@[simp]
lemma J_inv_eq_gradedGram : V.J⁻¹ = gradedGram Y.indexEquiv N⁻¹ := by
  rw [Y.gram_eq]
  refine inv_eq_left_inv ?_
  -- Blockwise: on the string both matrices are antidiagonal, with middle product (-N⁻¹) * (-N).
  simp [gradedGram, ← ext_iff, Matrix.mul_apply, reindex_equiv Y.indexEquiv, Matrix.one_apply]
  grind [Y.N_ne_zero_and_star_eq]

/-- The entry (a, b) of the adjoint J⁻¹ yᴴ J' is the conjugate of the entry of y at the dual indices
(σ'b, σa), times the entries J⁻¹(a, σa) and J'(σ'b, b). Here σ and σ' are the dual indices
`New.Grading.stringReversal` of `Y` and `Y'`. Both presentations have the same N. -/
lemma formAdjoint_apply (y : Matrix ι' ι (𝔸 E)) (a : ι) (b : ι') :
    V.formAdjoint V' y a b =
      gradedGram Y.indexEquiv N⁻¹ a (Y.stringReversal a) *
        star (y (Y'.stringReversal b) (Y.stringReversal a)) *
        gradedGram Y'.indexEquiv N (Y'.stringReversal b) b := by
  -- The entry is that of the row `a` of `J⁻¹ yᴴ` times `J'`.
  change ((V.J⁻¹.map toAdele * yᴴ) a ᵥ* V'.J.map toAdele) b = _
  simp [Y'.vecMul_J_apply, Y.J_inv_eq_gradedGram, map_gradedGram_mul_apply]

/-! ### The Bessel subgroup and its projection to U(X) -/

/-- g lies in `New.Grading.besselGroup` if and only if its matrix agrees with the identity at every
entry (i, k) such that weight(i) ≤ weight(k) and i or k is an index of the string. -/
lemma mem_besselGroup_iff {g : G E ε} :
    g ∈ Y.besselGroup ↔
      ∀ i k : ι, Y.gradeOf i ≤ Y.gradeOf k →
        (Y.indexEquiv.symm i).isRight ∨ (Y.indexEquiv.symm k).isRight →
        V.ratCoordMatrix g i k = (1 : Matrix ι ι (𝔸 E)) i k := by
  refine ⟨fun hg i k hle h_string ↦ ?_,
    fun h_one ↦ by simp_all [mem_besselGroup_iff_sub_one, reindex_equiv Y.indexEquiv]⟩
  -- `mem_besselGroup_iff_sub_one` gives the entries `(i, k)` with `k` on the string and of weight
  -- `≥ 0`. For the others `i` is on the string and of weight `≤ 0`; they come from `g⁻¹`, since the
  -- adjoint of `g⁻¹ - 1` is `g - 1` and duality negates the weights.
  have adj : V.formAdjoint V (V.ratCoordMatrix g⁻¹ - 1) = V.ratCoordMatrix g - 1 := by
    -- apply `(g⁻¹ y)† = y† g` to y = 1, and subtract 1† = 1
    simpa [formAdjoint, mul_sub, sub_mul, map_J_inv_mul_map_J] using
      V.formAdjoint_ratCoordMatrix_mul V g⁻¹ 1
  have of_dual :
      (V.ratCoordMatrix g⁻¹ - 1) (Y.stringReversal k) (Y.stringReversal i) = 0 →
      (V.ratCoordMatrix g - 1) i k = 0 :=
    fun h_dual ↦ by rw [← adj, Y.formAdjoint_apply Y, h_dual, star_zero, mul_zero, zero_mul]
  have direct : (if (Y.indexEquiv.symm k).isRight then 0 else 1) ≤ Y.gradeOf k →
      Y.gradeOf i ≤ Y.gradeOf k → (V.ratCoordMatrix g - 1) i k = 0 :=
    Y.mem_besselGroup_iff_sub_one.1 hg i k
  have dual : (if (Y.indexEquiv.symm (Y.stringReversal i)).isRight then 0 else 1) ≤
        Y.gradeOf (Y.stringReversal i) →
      Y.gradeOf (Y.stringReversal k) ≤ Y.gradeOf (Y.stringReversal i) →
      (V.ratCoordMatrix g⁻¹ - 1) (Y.stringReversal k) (Y.stringReversal i) = 0 :=
    Y.mem_besselGroup_iff_sub_one.1 (inv_mem hg) (Y.stringReversal k) (Y.stringReversal i)
  suffices (V.ratCoordMatrix g - 1) i k = 0 by simpa [sub_eq_zero]
  grind [stringReversal, gradeOf_stringReversal]

omit [Fintype X] in
/-- The X-block of the Gram matrix of `V` over the adeles is the standard form of the definite
space on X. -/
lemma submatrix_inl_map_J :
    (V.J.map toAdele).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) =
      stdForm E (1 : X → ℤˣ) := by
  simp [← ext_iff, Y.gram_eq, gradedGram, Matrix.one_apply]

/-- For g in `New.Grading.besselGroup`, the X-block B of its matrix in rational coordinates
satisfies Bᴴ S B = S, where S is the standard form of the definite space on X. -/
lemma submatrix_inl_ratCoordMatrix_unitary {g : G E ε} (hg : g ∈ Y.besselGroup) :
    ((V.ratCoordMatrix g).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl))ᴴ *
        stdForm E (1 : X → ℤˣ) *
        (V.ratCoordMatrix g).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) =
      stdForm E (1 : X → ℤˣ) := by
  have h_zero (a : Fin s) (x : X) (ha : s ≤ 2 * a.val + 1) :
      V.ratCoordMatrix g (Y.indexEquiv (Sum.inr a)) (Y.indexEquiv (Sum.inl x)) = 0 := by
    rw [Y.mem_besselGroup_iff.1 hg _ _ (by simp; omega) (by simp), Matrix.one_apply_ne (by simp)]
  calc
    _ = ((V.ratCoordMatrix g)ᴴ * V.J.map toAdele * V.ratCoordMatrix g).submatrix
          (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) := by
      -- The string contributes nothing, since dual string indices have opposite weights and g has
      -- no entry from X to a string index of weight ≤ 0.
      simp [← ext_iff, Matrix.mul_apply, reindex_equiv Y.indexEquiv, Y.gram_eq, gradedGram,
        Matrix.mul_assoc, Matrix.one_apply]
      grind -funext [star_zero, sum_eq_zero]
    _ = _ := by
      rw [show (V.ratCoordMatrix g)ᴴ * V.J.map toAdele * V.ratCoordMatrix g = V.J.map toAdele from
        (V.toRatCoords g).2, Y.submatrix_inl_map_J]

/-- On `New.Grading.besselGroup`, the X-block of the matrix in rational coordinates is
multiplicative. -/
lemma submatrix_inl_ratCoordMatrix_mul {g h : G E ε} (hg : g ∈ Y.besselGroup)
    (hh : h ∈ Y.besselGroup) :
    (V.ratCoordMatrix (g * h)).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) =
      (V.ratCoordMatrix g).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) *
        (V.ratCoordMatrix h).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) := by
  -- The string contributes nothing: an entry of `h` from `X` to a string vector needs its weight
  -- `> 0`, and an entry of `g` from it back to `X` needs its weight `< 0`.
  have h_string (x y : X) (a : Fin s) :
      V.ratCoordMatrix g (Y.indexEquiv (Sum.inl x)) (Y.indexEquiv (Sum.inr a)) *
        V.ratCoordMatrix h (Y.indexEquiv (Sum.inr a)) (Y.indexEquiv (Sum.inl y)) = 0 := by
    obtain h_nonneg | h_nonpos := le_total 0 (Y.gradeOf (Y.indexEquiv (Sum.inr a)))
    · rw [Y.mem_besselGroup_iff.1 hg _ _ (by rwa [gradeOf_inl]) (by simp),
        Matrix.one_apply_ne (by simp), zero_mul]
    · rw [Y.mem_besselGroup_iff.1 hh _ _ (by rwa [gradeOf_inl]) (by simp),
        Matrix.one_apply_ne (by simp), mul_zero]
  exact Matrix.ext fun x y ↦ by simp [Matrix.mul_apply, reindex_equiv Y.indexEquiv, h_string]

/-- The projection from `New.Grading.besselGroup` to the adelic unitary group of the standard
definite space on X: it takes an element to the X-block of its matrix in rational coordinates. -/
def besselProj : Y.besselGroup →* G E (1 : X → ℤˣ) :=
  .mk'
    (fun r : Y.besselGroup ↦ G.toUnitary.symm <| U.of (by simp)
      ((V.ratCoordMatrix r).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl))
      (Y.submatrix_inl_ratCoordMatrix_unitary r.property))
    fun a b ↦ (stdSpace E X).isEmbedding_ratCoordMatrix.injective <| by
      simpa [G.adeleMatrix] using Y.submatrix_inl_ratCoordMatrix_mul a.property b.property

/-- The matrix of `Y.besselProj r` is the X-block of the matrix of `r` in rational coordinates. -/
lemma adeleMatrix_besselProj (r : Y.besselGroup) :
    (Y.besselProj r).adeleMatrix =
      (V.ratCoordMatrix r).submatrix (Y.indexEquiv ∘ Sum.inl) (Y.indexEquiv ∘ Sum.inl) := by
  simp [besselProj, G.adeleMatrix]

@[fun_prop]
lemma continuous_besselProj : Continuous Y.besselProj := by
  simp only [G.continuous_iff, Function.comp_def, adeleMatrix_besselProj]
  fun_prop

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

end
end GRHReadable
end


