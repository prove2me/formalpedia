-- Prove2me | Definitions.hex_e6.hex_da.Def_GRHReadableT060
-- name    : GRHReadableT060
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:20:36.787399+00:00
-- url     : https://prove2.me/theorems/e6da19f2-74bd-5487-bbca-6d82fc6a402f
-- title:
--   Definitions bundle GRHReadableT060 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 103 declarations of that development: 14 definitions, 1 inductive type or structure, 1 instance and 87 theorems. The definitions and types are `GRHReadable.New.G.det`, `GRHReadable.New.G.onHom`, `GRHReadable.New.HCParam.DsModule`, `GRHReadable.New.HCParam.dsCoeffSmooth`, `GRHReadable.New.HCParam.dsGenerator`, `GRHReadable.New.HCParam.splitCoeff`, `GRHReadable.New.HCParam.splittingIntegral`, `GRHReadable.New.HCParam.splittingIntegrand`, `GRHReadable.New.IsCircleFactorization`, `GRHReadable.New.IsFlagDensity`, `GRHReadable.New.homSigns`, `GRHReadable.New.lowerLiePart`, `GRHReadable.New.openOrbit`, `GRHReadable.New.signBlocksHom`, `GRHReadable.New.splittable`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction`, `Lib.DiscreteSeries.FlenstedJensen.FlagDensities`, `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`, `Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability`, `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`, `Lib.Weil.DualPair.Defs`, `Lib.Weil.MixedModel.NamedData`, `Lib.Weil.MixedModel.SchwartzBruhat`.
--
--   **Imports.** It imports the bundles `GRHReadableT044` and `GRHReadableT045` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT076`, `GRHReadableT077`, `GRHReadableT078`, `GRHReadableT079`, `GRHReadableT080`, `GRHReadableT081` and `GRHReadableT083`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_f3.hex_db.Def_GRHReadableT044
import Definitions.hex_86.hex_4e.Def_GRHReadableT045

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- The real linear map `X ↦ N - J Nᴴ J` on complex matrices, where `J = diag ε` and `N` is
`lowerMask ε' o X` plus `c` times the diagonal of `X`. -/
noncomputable def lowerLiePart (c : ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (1 - mulLeftRight ℝ (Matrix n n ℂ) (signMatrix ε) (signMatrix ε) * starL' (A := Matrix n n ℂ) ℝ) *
    (lowerMask ε' o + c • entryMask Eq).restrictScalars ℝ

/-- The values of `lowerLiePart` lie in the Lie algebra of `U(diag ε)`. -/
lemma lowerLiePart_mem_unitaryLie (c : ℂ) (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z ∈ unitaryLie (signMatrix ε) := by
  let N : Matrix n n ℂ := lowerMask ε' o Z + c • entryMask Eq Z
  let J : Matrix n n ℂ := signMatrix ε
  have J_sq : J * J = 1 := IsHermitianInvolution.mul_self
  have J_herm : Jᴴ = J := IsHermitianInvolution.isHermitian.eq
  have h_left : (N - J * Nᴴ * J)ᴴ * J = Nᴴ * J - J * N := by
    simp [sub_mul, mul_assoc, J_sq, J_herm]
  have h_right : J * (N - J * Nᴴ * J) = J * N - Nᴴ * J := by
    simp [mul_sub, ← mul_assoc, J_sq]
  change (N - J * Nᴴ * J)ᴴ * J + J * (N - J * Nᴴ * J) = 0
  rw [h_left, h_right, sub_add_sub_cancel, sub_self]

/-- A chart at `1` adapted to the triangular matrices. Let `E` send `0` to `1` with strict
derivative the identity. Let `L` be real linear, with every `E (L Z)` block diagonal for `ε`, and
let `L Z` and `Z` have the same entries below the diagonal inside the blocks (`lowerMask` keeps
these entries). Then there is `ψ` with `ψ 1 = 0` and derivative the identity at `1` such that each
block diagonal `y` near `1` is the product of the block diagonal matrices `E (L (ψ y))` and
`1 + (1 - L) (ψ y)`, the second being invertible and triangular for the order `o`. -/
theorem exists_borel_chart (L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) {E : Matrix n n ℂ → Matrix n n ℂ}
    (E_deriv : HasStrictFDerivAt E (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 0)
    (E_zero : E 0 = 1) (hL_mem : ∀ Z : Matrix n n ℂ, E (L Z) ∈ blockDiagAlg ε)
    (hL_lower : ∀ Z : Matrix n n ℂ, lowerMask ε o (L Z) = lowerMask ε o Z) :
    ∃ ψ : Matrix n n ℂ → Matrix n n ℂ,
      (HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 ∧ ψ 1 = 0) ∧
      ∀ᶠ y : Matrix n n ℂ in 𝓝 1, y ∈ blockDiagAlg ε →
        letI a : Matrix n n ℂ := E (L (ψ y))
        letI b : Matrix n n ℂ := 1 + (1 - L) (ψ y)
        IsBorelMatrix o b ∧ (a ∈ blockDiagAlg ε ∧ b ∈ blockDiagAlg ε) ∧ y = a * b := by
  -- `ψ` is the local inverse of `f`, which maps `0` to `1` with derivative `L + (1 - L) = id`.
  let f (x : Matrix n n ℂ) : Matrix n n ℂ := E (L x) * (1 + (1 - L) x)
  have f_zero : f 0 = 1 := by simp [f, E_zero]
  have f_deriv : HasStrictFDerivAt f
      (ContinuousLinearEquiv.refl ℝ (Matrix n n ℂ)).toContinuousLinearMap 0 := by
    have first : HasStrictFDerivAt (fun x ↦ E (L x)) (.comp (.id ℝ (Matrix n n ℂ)) L) 0 :=
      .comp 0 (by simpa using E_deriv) L.hasStrictFDerivAt
    exact (first.mul' (.const_add 1 (1 - L).hasStrictFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun Z ↦ by simp [E_zero])
  let ψ : Matrix n n ℂ → Matrix n n ℂ := f_deriv.localInverse f _ 0
  have ψ_one : ψ 1 = 0 := by simpa [f_zero] using f_deriv.localInverse_apply_image
  have ψ_deriv : HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 := by
    simpa [f_zero] using f_deriv.to_localInverse.hasFDerivAt
  have right_inverse : ∀ᶠ y : Matrix n n ℂ in 𝓝 1, f (ψ y) = y := by
    simpa [f_zero] using f_deriv.eventually_right_inverse
  refine ⟨ψ, ⟨ψ_deriv, ψ_one⟩, ?_⟩
  -- Near `1`, `y = f x` is invertible, hence so are both factors.
  filter_upwards [right_inverse, Units.nhds 1] with y
  generalize ψ y = x
  rintro rfl h_unit h_mem
  obtain ⟨det_a, det_b⟩ : (E (L x)).det ≠ 0 ∧ (1 + (1 - L) x).det ≠ 0 := by
    simpa [f, isUnit_iff_isUnit_det] using h_unit
  have b_mem : 1 + (1 - L) x ∈ blockDiagAlg ε := by
    simpa [f, det_a] using mul_mem (blockDiagAlg.inv_mem (hL_mem x)) h_mem
  refine ⟨⟨fun i j hij ↦ ?_, det_b⟩, ⟨hL_mem x, b_mem⟩, rfl⟩
  -- Below the diagonal, `x - L x` vanishes inside the blocks by `hL_lower` and outside by `b_mem`.
  by_cases h_sign : ε i = ε j
  · have h_ne : i ≠ j := fun h_eq ↦ hij.ne (congrArg o h_eq.symm)
    simpa [h_sign, hij, h_ne, sub_eq_zero] using congr_fun₂ (hL_lower x).symm i j
  · exact mem_blockDiagAlg.1 b_mem i j h_sign

variable {ε ε' : n → ℤˣ} {o : n → ℤ} {M X : Type*} [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Let `ε'` be `1` or `ε`. An element of `U(diag ε)` that is block diagonal for `ε'` is joined to
`1` by a real analytic path of such elements. -/
theorem exists_analytic_path (hε : ε' = 1 ∨ ε' = ε) (g : USign ε)
    (hg : (g : Matrix n n ℂ) ∈ blockDiagAlg ε') :
    ∃ c : ℝ → USign ε,
      c 0 = 1 ∧
      c 1 = g ∧
      (∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ ↦ (c s : Matrix n n ℂ)) t) ∧
      ∀ t : ℝ, (c t : Matrix n n ℂ) ∈ blockDiagAlg ε' := by
  have analytic (X : unitaryLie (signMatrix ε)) (t : ℝ) :
      AnalyticAt ℝ (fun s : ℝ ↦ (expU (s • X) : Matrix n n ℂ)) t :=
    (NormedSpace.exp_analytic _).comp (f := fun s : ℝ ↦ s • (X : Matrix n n ℂ)) (by fun_prop)
  obtain rfl | rfl := hε
  · -- No condition on the path: write `g` as a product of two exponentials.
    obtain ⟨X, Y, rfl⟩ := exists_eq_expU_mul_expU g
    exact ⟨fun t ↦ expU (t • X) * expU (t • Y), by simp, by simp,
      fun t ↦ (analytic X t).mul (analytic Y t), by simp⟩
  · -- Here `g` lies in the compact subgroup, so it is the exponential of a block diagonal `X`.
    obtain ⟨X, exp_X, X_mem⟩ := exists_expU_eq_maxCompactU ⟨g, mem_maxCompactU.2 hg⟩
    refine ⟨fun t ↦ expU (t • X), by simp, by simp [exp_X], analytic X, fun t ↦ ?_⟩
    rw [mem_blockDiagAlg_iff_commute] at X_mem ⊢
    exact (X_mem.smul_right t).exp_right

/-- Let `o` be injective. An element of `U(diag ε)` that is triangular for the order `o` is
diagonal, with entries `exp (θ i * I)` of norm one. -/
theorem IsBorelMatrix.exists_eq_diagonal_exp (ho : o.Injective) {t : USign ε}
    (ht : IsBorelMatrix o t) :
    ∃ θ : n → ℝ, (t : Matrix n n ℂ) = diagonal fun i : n ↦ cexp (θ i * I) := by
  -- The inverse of `t` is triangular and equals `signMatrix * tᴴ * signMatrix`: so `t` vanishes on
  -- both sides of the diagonal, and the diagonal entries have norm one.
  have norm_one (i : n) : ‖(t : Matrix n n ℂ) i i‖ = 1 := by
    have norm_inv : ‖(t : Matrix n n ℂ) i i‖⁻¹ = ‖(t : Matrix n n ℂ) i i‖ := by
      simp [← _root_.norm_inv, ← ht.inv_apply_diag ho i, signMatrix, abs_unit_intCast,
        inv_coe_eq_mul_conjTranspose_mul]
    field_simp [norm_ne_zero_iff.2 (ht.diag_ne_zero ho i)] at norm_inv
    nlinarith [norm_nonneg ((t : Matrix n n ℂ) i i)]
  refine ⟨fun i ↦ arg ((t : Matrix n n ℂ) i i), ext fun i j ↦ ?_⟩
  obtain rfl | hij := eq_or_ne i j
  · simpa [norm_one i] using (norm_mul_exp_arg_mul_I ((t : Matrix n n ℂ) i i)).symm
  · rw [diagonal_apply_ne _ hij]
    obtain h_lt | h_gt := (ho.ne hij).lt_or_gt
    · simpa [signMatrix, inv_coe_eq_mul_conjTranspose_mul] using ht.inv.1 h_lt
    · exact ht.1 h_gt

variable [CompleteSpace X]

variable (ε o) in
/-- The translates of `x` by the circle `diag (s ^ o)` factor through an entire curve `A` from `1`
and a fixed block diagonal triangular `b`: `diag (s ^ o) * x = A s * (diag (s ^ o) * b)` for
`|s| = 1`. The diagonal of `b` gives the product of minors `weightMinors w x`. -/
structure IsCircleFactorization (w : n → ℤ) (x : Matrix n n ℂ) (A : ℂ → Matrix n n ℂ)
    (b : Matrix n n ℂ) : Prop where
  /-- `b` is block diagonal for `ε`. -/
  mem_blockDiagAlg : b ∈ blockDiagAlg ε
  /-- `b` is invertible and triangular for the order `o`. -/
  isBorelMatrix : IsBorelMatrix o b
  /-- `A` is entire. -/
  analyticAt : ∀ s : ℂ, AnalyticAt ℂ A s
  /-- `A` starts at the identity. -/
  apply_zero : A 0 = 1
  /-- The product of minors `weightMinors w x` is `∏ i, b i i ^ w i`. -/
  weightMinors_eq : weightMinors w x = diagChar w b
  /-- The factorisation on the unit circle. -/
  diagonal_mul_eq : ∀ s : Circle,
    diagonal (fun i : n ↦ (s : ℂ) ^ o i) * x = A s * (diagonal (fun i : n ↦ (s : ℂ) ^ o i) * b)

/-- For `|s| = 1`, conjugation by `diag (s ^ o)` multiplies the entry `(i, j)` of `lowerMask ε o Z`
(the entries `Z i j` with `o j < o i` and `ε i = ε j`, others `0`) by `s ^ (o i - o j)`, a natural
power of `s`. -/
lemma diagonal_mul_one_add_lowerMask (s : Circle) (Z : Matrix n n ℂ) :
    diagonal (fun i : n ↦ (s : ℂ) ^ o i) * (1 + lowerMask ε o Z) =
      (1 + of fun i j : n ↦ (s : ℂ) ^ (o i - o j).toNat * lowerMask ε o Z i j) *
        diagonal fun i : n ↦ (s : ℂ) ^ o i := by
  ext i j
  simp only [diagonal_mul, mul_diagonal, Matrix.add_apply, of_apply]
  by_cases h : o j < o i ∧ ε i = ε j
  · have h_pow : (s : ℂ) ^ (o i - o j).toNat * (s : ℂ) ^ o j = (s : ℂ) ^ o i := by
      rw [← zpow_natCast, ← zpow_add₀ (coe_ne_zero s), Int.toNat_of_nonneg (by omega),
        sub_add_cancel]
    rw [Matrix.one_apply_ne (show i ≠ j by grind), zero_add, zero_add, ← h_pow]
    ring
  · obtain rfl | h_ne := eq_or_ne i j <;> simp [*]

/-- For injective `o` the matrix `1 + lowerMask ε o Z`, which has diagonal entries `1` and off the
diagonal the entries `Z i j` with `o j < o i` and `ε i = ε j` (others `0`), is invertible and
triangular for the order `-o`. -/
lemma isBorelMatrix_one_add_lowerMask (ho : o.Injective) (Z : Matrix n n ℂ) :
    IsBorelMatrix (-o) (1 + lowerMask ε o Z) := by
  have triangular : (1 + lowerMask ε o Z).BlockTriangular (-o) := fun i j hij ↦ by
    simp [(neg_lt_neg_iff.1 hij : o i < o j).not_gt, show i ≠ j by grind]
  refine ⟨triangular, ?_⟩
  rw [det_eq_prod_diag_of_blockTriangular (neg_injective.comp ho) triangular]
  simp

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.FlagDensities
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.U end GRHReadable.New.U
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

section OpenFlagOrbit

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.U

variable {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ} {b c : Matrix n n ℂ}

/-- The set `G B` of matrices `g * b` with `g` in `U(diag ε)` and `b` invertible and upper
triangular for the order `o`: the preimage of an open orbit of `G` on flags. -/
def openOrbit (ε : n → ℤˣ) (o : n → ℤ) : Set (Matrix n n ℂ) :=
  {y : Matrix n n ℂ | ∃ g : USign ε, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧ y = g * b}

/-- The function `F` on matrices is a density on the flags of the order `o`:
`F (y * b) = |∏ i, b i i ^ (2ρ) i| ^ 2 • F y` for `y` invertible and `b` invertible and upper
triangular for `o`, where `2ρ = twoRho o ⊤`. The matrices `b` are upper triangular in the order of
increasing `o`, so this `2ρ` is minus the sum of the roots of the triangular group. -/
def IsFlagDensity {E : Type*} [SMul ℝ E] (o : n → ℤ) (F : Matrix n n ℂ → E) : Prop :=
  ∀ (y : GL n ℂ) (b : Matrix n n ℂ), IsBorelMatrix o b →
    F (y * b) = ‖diagChar (twoRho o ⊤) b‖ ^ 2 • F y

/-- Uniqueness of the factorisation. Let `o` be injective. If `g * b = g' * c` with `g`, `g'` in
`U(diag ε)`, `b`, `c` triangular and all ratios `c i i / b i i` positive reals, then `g = g'`. -/
lemma IsBorelMatrix.unitary_eq_of_mul_eq (ho : o.Injective) (ε : n → ℤˣ) {g g' : USign ε}
    (hb : IsBorelMatrix o b) (hc : IsBorelMatrix o c) (h_eq : g * b = g' * c)
    (h_pos : ∀ i : n, 0 < c i i / b i i) : g = g' := by
  -- Write `g = g' * t`. Then `t = c * b⁻¹` is triangular and in the group, hence diagonal with
  -- entries `exp (θ i * I)` of norm one; these are the positive numbers `c i i / b i i`.
  obtain ⟨t, rfl⟩ : ∃ t : USign ε, g' * t = g := mul_left_surjective g' g
  obtain rfl : t * b = c := by simpa [mul_assoc] using h_eq
  have ht : IsBorelMatrix o t := by simpa [hb.right] using hc.mul hb.inv
  obtain ⟨θ, hθ⟩ : ∃ θ : n → ℝ, (t : Matrix n n ℂ) = diagonal fun i : n ↦ cexp (θ i * I) :=
    ht.exists_eq_diagonal_exp ho
  have h_one (i : n) : cexp (θ i * I) = 1 := by
    simpa [hθ, hb.diag_ne_zero ho] using eq_coe_norm_of_nonneg (h_pos i).le
  exact Subtype.ext (Units.ext (by simp [hθ, h_one]))

/-- Let `o` be injective and `b` triangular. If `y` vanishes at all entries further below the
diagonal than `(i, j)`, then conjugation by `b` multiplies the entry `(i, j)` of `y` by
`b i i * b⁻¹ j j`. -/
lemma IsBorelMatrix.mul_mul_inv_apply (ho : o.Injective) (hb : IsBorelMatrix o b)
    {y : Matrix n n ℂ} {i j : n} (hy : ∀ k l : n, o i - o j < o k - o l → y k l = 0) :
    (b * y * b⁻¹) i j = b i i * y i j * b⁻¹ j j := by
  simp_rw [mul_apply, sum_mul, ← sum_product']
  refine sum_eq_single_of_mem (j, i) (by simp) fun ⟨l, k⟩ _ h_ne ↦ ?_
  -- An outer factor vanishes unless `o i ≤ o k` and `o l ≤ o j`; in that case `y k l` vanishes.
  have b_tri : o k < o i → b i k = 0 := fun h ↦ hb.left h
  have inv_tri : o j < o l → b⁻¹ l j = 0 := fun h ↦ hb.inv.left h
  have h_further : o i ≤ o k → o l ≤ o j → o i - o j < o k - o l := by grind [Function.Injective]
  change b i k * y k l * b⁻¹ l j = 0
  grind

/-- Let `o` be injective and `J = diag ε`. The real coordinates (`skewCoords`: real plus imaginary
part, divided by `√2` off the diagonal) of `J * (N - J Nᴴ J)`, where `N` is the part of `Z` below
the diagonal plus half its diagonal, in terms of the entries of `Z` on and below the diagonal. -/
lemma skewCoords_signMatrix_mul_lowerLiePart_apply (ho : o.Injective) (ε : n → ℤˣ)
    (Z : Matrix n n ℂ) (i j : n) :
    skewCoords (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j =
      if o j < o i then ε i * ((Z i j).re + (Z i j).im) / √2
      else if o i < o j then ε j * ((Z j i).im - (Z j i).re) / √2
      else ε i * (Z i i).im := by
  -- With `N` the part of `Z` below the diagonal plus half its diagonal, the matrix is
  -- `J * (N - J * Nᴴ * J) = J * N - Nᴴ * J`. In each case we compute its entry `(i, j)`.
  have h_sign : (ε i * ε i : ℂ) = 1 := by exact_mod_cast Int.units_coe_mul_self (ε i)
  rcases lt_trichotomy (o i) (o j) with h_lt | h_eq | h_gt
  · have h_ne : i ≠ j := ne_of_apply_ne o h_lt.ne
    have h_entry : (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j = -(star (Z j i) * ε j) := by
      simp [lowerLiePart, signMatrix, h_lt, h_lt.not_gt, h_ne.symm, h_ne, ← mul_assoc, h_sign]
    simp [skewCoords, h_entry, h_lt, h_lt.not_gt, h_ne, field, neg_add_eq_sub]
  · obtain rfl : i = j := ho h_eq
    have h_entry : (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i i = ε i * (Z i i).im * I := by
      simp [lowerLiePart, signMatrix, mul_sub, ← mul_assoc, h_sign, im_eq_sub_conj, field]
    simp [skewCoords, h_entry]
  · have h_ne : i ≠ j := ne_of_apply_ne o h_gt.ne'
    have h_entry : (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j = ε i * Z i j := by
      simp [lowerLiePart, signMatrix, h_gt, h_gt.not_gt, h_ne.symm, h_ne]
    simp [skewCoords, h_entry, h_gt, h_ne, mul_add]

section

omit [Fintype n]

/-- Off the diagonal, the coordinate `y i j` is read off from the entry `(i, j)` of
`skewOfReal y`. -/
lemma re_add_im_skewOfReal_div (y : Matrix n n ℝ) {i j : n} (h_ne : i ≠ j) :
    ((skewOfReal y i j).re + (skewOfReal y i j).im) / √2 = y i j := by
  simp [skewOfReal, h_ne, ← add_div, div_div]

/-- Off the diagonal, the coordinate `y i j` is read off from the entry `(j, i)` of
`skewOfReal y`. -/
lemma im_sub_re_skewOfReal_swap_div (y : Matrix n n ℝ) {i j : n} (h_ne : i ≠ j) :
    ((skewOfReal y j i).im - (skewOfReal y j i).re) / √2 = y i j := by
  simp [skewOfReal, h_ne.symm, ← sub_div, div_div]

lemma im_skewOfReal_diag (y : Matrix n n ℝ) (i : n) : (skewOfReal y i i).im = y i i := by
  simp [skewOfReal]

end

omit [DecidableEq n] in
/-- Let `o` be injective and `d` a vector with nonzero entries. The product over all pairs
`(i, j)` of the ratio of `d` at the later index to `d` at the earlier index is
`(∏ i, d i ^ (2ρ) i) ^ 2`, where `2ρ = twoRho o ⊤`. -/
lemma prod_prod_ite_div_eq_prod_zpow_twoRho_sq (ho : o.Injective) {d : n → ℝ}
    (hd : ∀ i : n, d i ≠ 0) :
    (∏ i : n, ∏ j : n, if o i < o j then d j / d i else d i / d j) =
      (∏ i : n, d i ^ twoRho o ⊤ i) ^ 2 := by
  let r (i j : n) : ℝ := (if o j < o i then d i else 1) / if o i < o j then d i else 1
  have h_row (i : n) : d i ^ twoRho o ⊤ i = ∏ j : n, r i j := by
    simp [r, twoRho, zpow_sub₀ (hd i), prod_div_distrib, ← prod_filter]
  have h_pair (i j : n) : (if o i < o j then d j / d i else d i / d j) = r i j * r j i := by
    rcases lt_trichotomy (o i) (o j) with h_lt | h_eq | h_gt
    · simp [r, h_lt, h_lt.not_gt, div_eq_inv_mul]
    · simp [r, hd, ho h_eq]
    · simp [r, h_gt, h_gt.not_gt, div_eq_mul_inv]
  calc _ = (∏ i : n, ∏ j : n, r i j) * ∏ i : n, ∏ j : n, r j i := by
        simp only [h_pair, prod_mul_distrib]
    _ = (∏ i : n, ∏ j : n, r i j) ^ 2 := by rw [sq, prod_comm (f := fun i j : n ↦ r j i)]
    _ = (∏ i : n, d i ^ twoRho o ⊤ i) ^ 2 := by simp only [h_row]

/-- The Jacobian. Let `o` be injective, `b` triangular with positive diagonal, `J = diag ε`,
`J' = diag ε'`. Take a skew-Hermitian `Y` (real coordinates `New.skewOfReal`), conjugate `J' * Y` by
`b`, and project to the Lie algebra of `U(J)` by `New.lowerLiePart ε 1 o 2⁻¹`, the map
`X ↦ N - J Nᴴ J` with `N = lowerMask 1 o X` plus half the diagonal of `X`. Then multiply by `J` and
read off coordinates by `New.skewCoords`. The determinant of this real linear map has absolute value
`|∏ i, b i i ^ (2ρ) i| ^ 2`, where `(2ρ) i = #{j | o j < o i} - #{j | o i < o j}`. -/
lemma abs_det_lowerLiePart (ho : o.Injective) (ε : n → ℤˣ) (hb : IsBorelMatrix o b)
    (h_pos : ∀ i : n, 0 < b i i) (ε' : n → ℤˣ) :
    |(skewCoords ∘ₗ mulLeft ℝ (signMatrix ε) ∘ₗ lowerLiePart ε 1 o 2⁻¹ ∘ₗ
        mulLeftRight ℝ (b, b⁻¹) ∘ₗ mulLeft ℝ (signMatrix ε') ∘ₗ skewOfReal).det| =
      ‖diagChar (twoRho o ⊤) b‖ ^ 2 := by
  -- Order the pairs `(i, j)` first by their distance `|o i - o j|` from the diagonal. Conjugation
  -- by `b` multiplies an entry by `b i i / b j j` and adds only entries further below the diagonal,
  -- so the matrix `T` of the map is triangular, and we multiply its diagonal entries.
  let key (p : n × n) : ℤ ×ₗ ℤ ×ₗ ℤ := toLex (|o p.1 - o p.2|, toLex (o p.1, o p.2))
  have key_inj : key.Injective := fun p q h_key ↦ by simp_all [key, ho.eq_iff, Prod.ext_iff]
  let pairOrder : LinearOrder (n × n) := .lift' key key_inj
  have h_real (i : n) : ∃ d : ℝ, 0 < d ∧ (d : ℂ) = b i i := RCLike.pos_iff_exists_ofReal.1 (h_pos i)
  choose d hd_pos hd using h_real
  rw [← det_toMatrix (stdBasis ℝ n n)]
  set T : Matrix (n × n) (n × n) ℝ := toMatrix (stdBasis ℝ n n) (stdBasis ℝ n n) _ with hT_def
  -- Column `q` of `T` holds the coordinates of the image of `Z q = b * (J' * Y q) * b⁻¹`.
  let Y (q : n × n) : Matrix n n ℂ := skewOfReal (Matrix.single q.1 q.2 1)
  let Z (q : n × n) : Matrix n n ℂ := b * (signMatrix ε' * Y q) * b⁻¹
  have T_apply (p q : n × n) :
      T p q = skewCoords (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ (Z q)) p.1 p.2 := by
    simp [hT_def, Z, Y, toMatrix_apply, stdBasis, single_eq_of_single_single]
  have Z_apply (q : n × n) (i j : n) (h_dist : |o q.1 - o q.2| ≤ o i - o j) :
      Z q i j = (ε' i * d i / d j : ℝ) * Y q i j := by
    have h_zero (k l : n) (h_further : o i - o j < o k - o l) : (signMatrix ε' * Y q) k l = 0 := by
      have h_ne : ¬(q.1 = k ∧ q.2 = l) ∧ ¬(q.1 = l ∧ q.2 = k) := by grind
      simp [Y, signMatrix, skewOfReal, Matrix.single_apply, h_ne]
    calc Z q i j = b i i * (signMatrix ε' * Y q) i j * b⁻¹ j j := hb.mul_mul_inv_apply ho h_zero
      _ = _ := by simp [signMatrix, hb.inv_apply_diag ho, hd, field]
  -- The entries of `T` on and below its diagonal.
  let x (i j : n) : ℝ := ε i * (ε' i * d i / d j)
  have hT (i j : n) (q : n × n) (hq : q ≤ (i, j)) :
      T (i, j) q = (if o i < o j then x j i else x i j) * Matrix.single q.1 q.2 1 i j := by
    have h_dist : |o q.1 - o q.2| ≤ |o i - o j| := Prod.Lex.monotone_fst _ _ hq
    rw [T_apply, skewCoords_signMatrix_mul_lowerLiePart_apply ho]
    rcases lt_trichotomy (o i) (o j) with h_lt | h_eq | h_gt
    · rw [ite_eq_right h_lt.not_gt, ite_eq_left h_lt, ite_eq_left h_lt, Z_apply q j i (by grind),
        re_ofReal_mul, im_ofReal_mul,
        ← im_sub_re_skewOfReal_swap_div (Matrix.single q.1 q.2 1) (ne_of_apply_ne o h_lt.ne)]
      ring
    · obtain rfl : i = j := ho h_eq
      simp [Z_apply q i i (by simpa using h_dist), Y, im_skewOfReal_diag, x, mul_assoc]
    · rw [ite_eq_left h_gt, ite_eq_right h_gt.not_gt, Z_apply q i j (by grind), re_ofReal_mul,
        im_ofReal_mul, ← re_add_im_skewOfReal_div (Matrix.single q.1 q.2 1)
          (ne_of_apply_ne o h_gt.ne')]
      ring
  have h_tri : T.IsUpperTriangular := fun p q (hq : q < p) ↦ by
    rw [hT p.1 p.2 q hq.le, single_apply_of_ne _ _ _ _ _ (Prod.ext_iff.not.1 hq.ne), mul_zero]
  have h_abs (i j : n) : |T (i, j) (i, j)| = if o i < o j then d j / d i else d i / d j := by
    simp [hT, x, apply_ite abs, abs_div, abs_mul, abs_unit_intCast, abs_of_pos (hd_pos _)]
  calc |T.det| = ∏ i : n, ∏ j : n, if o i < o j then d j / d i else d i / d j := by
        simp only [det_of_isUpperTriangular h_tri, abs_prod, Fintype.prod_prod_type, h_abs]
    _ = (∏ i : n, d i ^ twoRho o ⊤ i) ^ 2 :=
        prod_prod_ite_div_eq_prod_zpow_twoRho_sq ho fun i ↦ (hd_pos i).ne'
    _ = ‖diagChar (twoRho o ⊤) b‖ ^ 2 := by simp [diagChar, ← hd, abs_of_pos (hd_pos _)]

/-- For injective `o`, a point of the open orbit is `g * b` with `g` in `U(diag ε)` and `b`
triangular with positive diagonal. -/
lemma exists_mul_isBorelMatrix_of_mem_openOrbit (ho : o.Injective) (ε : n → ℤˣ) {y : Matrix n n ℂ}
    (hy : y ∈ openOrbit ε o) :
    ∃ g : USign ε, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧ (∀ i : n, 0 < b i i) ∧ g * b = y := by
  obtain ⟨g, b, hb, rfl⟩ := hy
  -- Move the phases of the diagonal of `b` into `g`.
  let t : USign ε := diagTorus ε fun i : n ↦
    ⟨‖b i i‖ / b i i, by simp [Submonoid.unitSphere, hb.diag_ne_zero ho]⟩
  have ht : IsBorelMatrix o t := ⟨blockTriangular_diagonal _, GeneralLinearGroup.det_ne_zero t.1⟩
  refine ⟨g * t⁻¹, t * b, ht.mul hb, fun i ↦ ?_, by simp [mul_assoc]⟩
  simp [t, diagTorus, hb.diag_ne_zero ho]

/-- A chart at `1` for the factorisation. There is `ψ` with `ψ 1 = 0` and derivative the identity
at `1` such that each matrix `x` near `1` is `exp (L (ψ x)) * b`, where
`L = lowerLiePart ε 1 o 2⁻¹` takes values in the Lie algebra of `U(diag ε)` and `b` is triangular
with positive diagonal. -/
lemma exists_chart_exp_lowerLiePart_mul_borel (ε : n → ℤˣ) (o : n → ℤ) :
    ∃ ψ : Matrix n n ℂ → Matrix n n ℂ,
      HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 ∧ ψ 1 = 0 ∧
      ∀ᶠ x : Matrix n n ℂ in nhds 1, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧
        (∀ i : n, 0 < b i i) ∧ x = NormedSpace.exp (lowerLiePart ε 1 o 2⁻¹ (ψ x)) * b := by
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε 1 o 2⁻¹
  have L_lower (Z : Matrix n n ℂ) : lowerMask 1 o (L Z) = lowerMask 1 o Z := by
    simp [L, lowerLiePart, signMatrix]
    grind
  obtain ⟨ψ, ⟨ψ_deriv, ψ_one⟩, chart⟩ :=
    exists_borel_chart 1 o L hasStrictFDerivAt_exp_zero NormedSpace.exp_zero (by simp) L_lower
  have accretive : ∀ᶠ x : Matrix n n ℂ in nhds 1, (1 + ψ x).IsAccretive :=
    ψ_deriv.continuousAt.const_add 1
      (IsAccretive.setOf_mem_nhds (by simp [ψ_one, PosDef.one.isAccretive]))
  refine ⟨ψ, ψ_deriv, ψ_one, (chart.and accretive).mono fun x ⟨hx, x_accretive⟩ ↦ ?_⟩
  obtain ⟨tri, -, x_eq⟩ := hx (by simp)
  refine ⟨1 + (1 - L) (ψ x), tri, fun i ↦ ?_, x_eq⟩
  -- The diagonal of `1 + (1 - L) (ψ x)` is the real part of that of `1 + ψ x`.
  simpa [L, lowerLiePart, lt_def, ← two_mul, signMatrix, mul_right_comm, ← Int.cast_mul]
    using x_accretive.diag_pos

/-- The set `openOrbit ε o = G B` is a neighbourhood of each of its points. -/
lemma openOrbit_mem_nhds (ε : n → ℤˣ) {y : Matrix n n ℂ} (hy : y ∈ openOrbit ε o) :
    openOrbit ε o ∈ nhds y := by
  obtain ⟨g, c, hc, rfl⟩ := hy
  obtain ⟨ψ, -, -, chart⟩ := exists_chart_exp_lowerLiePart_mul_borel ε o
  -- Carry the chart at `1` to `g * c` by the map `A` that takes `g * c` to `1`.
  let A : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := .mulLeftRight ℝ _ (g : Matrix n n ℂ)⁻¹ c⁻¹
  have A_tendsto : Filter.Tendsto A (nhds (g * c)) (nhds 1) :=
    A.cont.tendsto' (g * c) 1 (by simp [A, hc.2])
  filter_upwards [A_tendsto.eventually chart] with x ⟨b, hb, _, A_x⟩
  let u : USign ε := expU ⟨_, lowerLiePart_mem_unitaryLie ε 1 o 2⁻¹ (ψ (A x))⟩
  refine ⟨g * u, b * c, hb.mul hc, ?_⟩
  calc x = g * A x * c := by simp [A, mul_assoc, hc.2]
    _ = (g * u : USign ε) * (b * c) := by
      rw [A_x]
      simp [u, mul_assoc]

/-- Let `o` be injective and `y = Φ y * B y` for `y` in the open orbit, with `Φ y` in `U(diag ε)`
and `B y` triangular with positive diagonal. Then at each point `y` of the orbit `Φ` has the
derivative `Z ↦ Φ y * L ((Φ y)⁻¹ * Z * (B y)⁻¹)`, where `L = lowerLiePart ε 1 o 2⁻¹`. -/
lemma hasFDerivAt_unitary_factor_of_mem_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {Φ : Matrix n n ℂ → USign ε} {B : Matrix n n ℂ → Matrix n n ℂ}
    (tri : ∀ y ∈ openOrbit ε o, IsBorelMatrix o (B y))
    (pos : ∀ y ∈ openOrbit ε o, ∀ i : n, 0 < B y i i) (factor : ∀ y ∈ openOrbit ε o, Φ y * B y = y)
    {y : Matrix n n ℂ} (hy : y ∈ openOrbit ε o) :
    HasFDerivAt (fun x : Matrix n n ℂ ↦ (Φ x : Matrix n n ℂ))
      ((Φ y : Matrix n n ℂ) • lowerLiePart ε 1 o 2⁻¹ ∘L
        ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) (Φ y : Matrix n n ℂ)⁻¹ (B y)⁻¹) y := by
  obtain ⟨ψ, ψ_deriv, ψ_one, chart⟩ := exists_chart_exp_lowerLiePart_mul_borel ε o
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε 1 o 2⁻¹
  -- Carry the chart at `1` to `y` by the map `A` that takes `y` to `1`.
  let A : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := .mulLeftRight ℝ _ (Φ y : Matrix n n ℂ)⁻¹ (B y)⁻¹
  have A_y : A y = 1 := by simpa [A, (tri y hy).2] using (congrArg A (factor y hy)).symm
  have near : ∀ᶠ x : Matrix n n ℂ in nhds y,
      (Φ x : Matrix n n ℂ) = Φ y * NormedSpace.exp (L (ψ (A x))) := by
    filter_upwards [(A.cont.tendsto' y 1 A_y).eventually chart, openOrbit_mem_nhds ε hy]
      with x ⟨b, tri_b, pos_b, (A_x : A x = NormedSpace.exp (L (ψ (A x))) * b)⟩ hx
    let u : USign ε := expU ⟨L (ψ (A x)), lowerLiePart_mem_unitaryLie ε 1 o 2⁻¹ (ψ (A x))⟩
    have x_eq : Φ x * B x = (Φ y * u : USign ε) * (b * B y) := by
      simpa [factor x hx, A, u, mul_assoc, (tri y hy).2]
        using congrArg ((Φ y : Matrix n n ℂ) * · * B y) A_x
    -- Both factorisations of `x` have positive diagonal, so they agree.
    rw [(tri x hx).unitary_eq_of_mul_eq ho ε (tri_b.mul (tri y hy)) x_eq fun i ↦ ?_]
    · simp [u]
    · simp [tri_b.mul_apply_diag ho (tri y hy), pos_b, pos y hy, pos x hx]
  -- So near `y` the map `Φ` is `Φ y * exp (L (ψ (A x)))`; differentiate.
  have exp_deriv : HasFDerivAt (fun x : Matrix n n ℂ ↦ NormedSpace.exp (L (ψ x))) L (A y) := by
    rw [A_y]
    exact HasFDerivAt.comp 1 (g' := 1) (by simpa [ψ_one] using hasFDerivAt_exp_zero)
      (L.hasFDerivAt.comp 1 ψ_deriv)
  exact ((exp_deriv.comp y A.hasFDerivAt).const_mul (Φ y)).congr_of_eventuallyEq near

lemma isOpen_openOrbit (ε : n → ℤˣ) (o : n → ℤ) : IsOpen (openOrbit ε o) :=
  isOpen_iff_mem_nhds.2 fun _ hy ↦ openOrbit_mem_nhds ε hy

/-- Let `o` be injective and `y = Φ y * B y` for `y` in the open orbit, with `Φ y` in `U(diag ε)`
and `B y` triangular with positive diagonal. Let `c` map real matrices to `U(diag ε')`, be
differentiable at `y`, and let `x * c y` lie in the orbit. Then the Jacobian of `z ↦ Φ (x * c z)` at
`y` (the absolute value of the determinant of the logarithmic derivative
`logDerivU f y v = (f y)ᴴ * J * f' v` (`J` the sign matrix of the group of `f`, `f'` the derivative
of `f` at `y`) in the real coordinates `skewCoords`) is `|∏ i, b i i ^ (2ρ) i| ^ 2` times that of
`c`, where `b = B (x * c y)` and `2ρ = twoRho o ⊤`. -/
lemma abs_det_logDerivU_unitary_factor (ho : o.Injective) {ε ε' : n → ℤˣ}
    {Φ : Matrix n n ℂ → USign ε} {B : Matrix n n ℂ → Matrix n n ℂ}
    (tri : ∀ y ∈ openOrbit ε o, IsBorelMatrix o (B y))
    (pos : ∀ y ∈ openOrbit ε o, ∀ i : n, 0 < B y i i) (factor : ∀ y ∈ openOrbit ε o, Φ y * B y = y)
    (x : GL n ℂ) {c : Matrix n n ℝ → USign ε'} {y : Matrix n n ℝ} (c_diff : DifferentiableAtU c y)
    (hy : (x : Matrix n n ℂ) * c y ∈ openOrbit ε o) :
    |(skewCoords ∘ₗ logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y).det| =
      ‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2 * |(skewCoords ∘ₗ logDerivU c y).det| := by
  -- Write `x * c y = u * b`, `J = signMatrix ε`, `J' = signMatrix ε'` and `dc` for the derivative
  -- of `c`. The derivative of `Φ (x * c z)` is `u * L (u⁻¹ * x * dc * b⁻¹)`, and
  -- `u⁻¹ * x * dc = b * J' * logDerivU c y` with `logDerivU c y` skew-Hermitian.
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε 1 o 2⁻¹
  let u : USign ε := Φ (x * c y)
  let b : Matrix n n ℂ := B (x * c y)
  let dc : Matrix n n ℝ →L[ℝ] Matrix n n ℂ := fderiv ℝ (fun z ↦ (c z : Matrix n n ℂ)) y
  have deriv : HasFDerivAt (fun z : Matrix n n ℝ ↦ (Φ (x * c z) : Matrix n n ℂ))
      (((u : Matrix n n ℂ) • L ∘L .mulLeftRight ℝ _ (u : Matrix n n ℂ)⁻¹ b⁻¹) ∘L
        ((x : Matrix n n ℂ) • dc)) y :=
    (hasFDerivAt_unitary_factor_of_mem_openOrbit ho ε tri pos factor hy).comp y
      (f := fun z ↦ (x : Matrix n n ℂ) * c z) (c_diff.hasFDerivAt.const_mul _)
  have x_eq : (x : Matrix n n ℂ) = u * b * (c y : Matrix n n ℂ)⁻¹ := by simp [u, b, factor _ hy]
  have h_log (v : Matrix n n ℝ) : logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y v =
      signMatrix ε * L (b * (signMatrix ε' * logDerivU c y v) * b⁻¹) :=
    calc _ = (u : Matrix n n ℂ)ᴴ * signMatrix ε * u * L ((u : Matrix n n ℂ)⁻¹ * (x * dc v) * b⁻¹) :=
        by simp [logDerivU, deriv.fderiv, u, mul_assoc]
      _ = _ := by simp [mem_U.1 u.prop, x_eq, dc, logDerivU, inv_coe_eq_mul_conjTranspose_mul (c y),
        ← mul_assoc]
  have h_comp : skewCoords ∘ₗ logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y =
      (skewCoords ∘ₗ mulLeft ℝ (signMatrix ε) ∘ₗ L ∘ₗ mulLeftRight ℝ (b, b⁻¹) ∘ₗ
        mulLeft ℝ (signMatrix ε') ∘ₗ skewOfReal) ∘ₗ skewCoords ∘ₗ logDerivU c y :=
    LinearMap.ext fun v ↦ by simp [h_log, conjTranspose_logDerivU c_diff]
  rw [h_comp, det_comp, abs_mul, abs_det_lowerLiePart ho ε (tri _ hy) (pos _ hy) ε']

/-- Change of variables on flags. Let `o` be injective, `B` its triangular group, `x` invertible and
`f` a real density on flags (it scales under `B` by the modulus character). Then the integral of the
positive part of `f` over `x U(ε') ∩ U(ε) B`, for the Haar measure `volume` of `U(ε')` (in Cayley's
chart `cayleyChart`, the density `cayleyDensity / volU (card n)`, as for every signature) moved by
`x`, is at most that over `U(ε) ∩ x U(ε') B`. -/
lemma lintegral_openOrbit_le (ho : o.Injective) (ε ε' : n → ℤˣ) (x : GL n ℂ) (f : Matrix n n ℂ → ℝ)
    (hf : IsFlagDensity o f) :
    ∫⁻ g : USign ε', (openOrbit ε o).indicator (ENNReal.ofReal ∘ f) (x * g) ≤
      ∫⁻ g : USign ε, {y : Matrix n n ℂ | (x : Matrix n n ℂ)⁻¹ * y ∈ openOrbit ε' o}.indicator
        (ENNReal.ofReal ∘ f) g := by
  -- Factor each `y` of the orbit as `Φ y * B y`, with `B y` triangular with positive diagonal.
  choose! Φ B tri pos factor using fun y : Matrix n n ℂ ↦
    exists_mul_isBorelMatrix_of_mem_openOrbit ho ε (y := y)
  have Φ_eq (y : Matrix n n ℂ) (hy : y ∈ openOrbit ε o) : y * (B y)⁻¹ = Φ y := by
    simpa [(tri y hy).2] using congrArg (· * (B y)⁻¹) (factor y hy).symm
  -- Change variables by `g ↦ Φ (x * g)` from `U(ε')`, in Cayley's chart `c` on `D`, to `U(ε)`.
  let c : Matrix n n ℝ → USign ε' := cayleyChart (signMatrix ε')
  let D : Set (Matrix n n ℝ) := {y | (cayleyDenom (signMatrix ε') y).det ≠ 0}
  let S : Set (Matrix n n ℝ) := {y | (x : Matrix n n ℂ) * c y ∈ openOrbit ε o}
  have h_open : IsOpen {g : USign ε' | (x : Matrix n n ℂ) * g ∈ openOrbit ε o} :=
    (isOpen_openOrbit ε o).preimage (by fun_prop)
  have hS : MeasurableSet S := measurable_cayleyChart h_open.measurableSet
  -- `c y * (B (x * c y))⁻¹ = x⁻¹ * Φ (x * c y)` is a factorisation for `U(ε')`, which is unique.
  have inj : (S ∩ D).InjOn fun y ↦ Φ (x * c y) := by
    rintro z ⟨hzS, hzD⟩ y ⟨hyS, hyD⟩ (hΦ : Φ (x * c z) = Φ (x * c y))
    have h_eq : c z * (B (x * c z))⁻¹ = c y * (B (x * c y))⁻¹ :=
      x.isUnit.mul_left_cancel (by simp only [← mul_assoc, Φ_eq _ hzS, Φ_eq _ hyS, hΦ])
    have h_pos (i : n) : 0 < (B (x * c y))⁻¹ i i / (B (x * c z))⁻¹ i i := by
      simp [(tri _ hzS).inv_apply_diag ho, (tri _ hyS).inv_apply_diag ho, pos _ hzS, pos _ hyS]
    exact cayleyChart_injOn hzD hyD
      ((tri _ hzS).inv.unitary_eq_of_mul_eq ho ε' (tri _ hyS).inv h_eq h_pos)
  -- The Jacobian is the density `w y` of `c` times the modulus character `m y` of `B (x * c y)`.
  let w (y : Matrix n n ℝ) : ℝ := cayleyDensity (signMatrix ε') y
  let m (y : Matrix n n ℝ) : ℝ := ‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2
  have jac (y : Matrix n n ℝ) (hy : y ∈ S ∩ D) : DifferentiableAtU (fun z ↦ Φ (x * c z)) y ∧
      |(skewCoords ∘ₗ logDerivU (fun z ↦ Φ (x * c z)) y).det| = m y * w y := by
    obtain ⟨hyS, hyD⟩ := hy
    obtain ⟨c_diff : DifferentiableAtU c y, c_jac⟩ := abs_det_logDerivU_cayleyChart hyD
    have Φ_diff : DifferentiableAt ℝ (fun v : Matrix n n ℂ ↦ (Φ v : Matrix n n ℂ)) (x * c y) :=
      (hasFDerivAt_unitary_factor_of_mem_openOrbit ho ε tri pos factor hyS).differentiableAt
    refine ⟨Φ_diff.comp (f := fun z ↦ (x : Matrix n n ℂ) * c z) y (c_diff.const_mul _), ?_⟩
    rw [abs_det_logDerivU_unitary_factor ho tri pos factor x c_diff hyS, c_jac]
  -- Change of variables, up to a scalar `u = exp (i t)` that left invariance removes again.
  let vol : ℝ := volU (Fintype.card n)
  obtain ⟨u, change⟩ : ∃ u : USign ε, ∀ F : USign ε → ENNReal,
      ∫⁻ y in S ∩ D, .ofReal (m y * w y / vol) * F (u * Φ (x * c y)) ≤ ∫⁻ g, F g :=
    (Haar.lintegral_chart_rotate_le (.refl ℝ (Matrix n n ℝ)) (.id volume)
      (hS.inter (by measurability)) inj (fun y hy ↦ (jac y hy).1)
      fun y hy ↦ (jac y hy).2).exists.elim fun t ht ↦ ⟨circleScalar t, ht⟩
  let F (g : USign ε) : ENNReal :=
    {y : Matrix n n ℂ | (x : Matrix n n ℂ)⁻¹ * y ∈ openOrbit ε' o}.indicator (.ofReal ∘ f) g
  have pointwise (y : Matrix n n ℝ) :
      .ofReal (w y / vol) * (openOrbit ε o).indicator (ENNReal.ofReal ∘ f) (x * c y) =
        S.indicator (fun y ↦ .ofReal (m y * w y / vol) * F (Φ (x * c y))) y := by
    -- For `g = c y`: `x⁻¹ Φ (x g) = g (B (x g))⁻¹` lies in `U(ε') B`, and `x g = Φ (x g) B (x g)`.
    by_cases mem : (x : Matrix n n ℂ) * c y ∈ openOrbit ε o
    · have mem_inv : (x : Matrix n n ℂ)⁻¹ * Φ (x * c y) ∈ openOrbit ε' o :=
        ⟨c y, (B (x * c y))⁻¹, (tri _ mem).inv, by simp [← Φ_eq _ mem, mul_assoc]⟩
      have f_eq : f (x * c y) = m y * f (Φ (x * c y)) := by
        simpa only [factor _ mem, smul_eq_mul] using hf (Φ (x * c y)) (B (x * c y)) (tri _ mem)
      simp [S, F, m, mem_inv, mem, f_eq, mul_left_comm, mul_assoc, mul_div_assoc]
    · simp [S, mem]
  calc _ = ∫⁻ y in D, .ofReal (w y / vol) * (openOrbit ε o).indicator (.ofReal ∘ f) (x * c y) :=
        lintegral_eq_cayleyChart _
    _ = ∫⁻ y in S ∩ D, .ofReal (m y * w y / vol) * F (Φ (x * c y)) := by
        rw [lintegral_congr pointwise, setLIntegral_indicator hS]
    _ ≤ ∫⁻ g, F (u⁻¹ * g) := by simpa only [inv_mul_cancel_left] using change fun g ↦ F (u⁻¹ * g)
    _ = ∫⁻ g, F g := lintegral_mul_left_eq_self F u⁻¹

/-- By Gram-Schmidt every invertible matrix is a unitary times a triangular matrix. -/
lemma mem_openOrbit_one (o : n → ℤ) (y : GL n ℂ) : (y : Matrix n n ℂ) ∈ openOrbit 1 o := by
  obtain ⟨b, b_tri, b_unit⟩ := exists_orthonormal_mul o ⟨y.inv, y.inv_val⟩
  exact ⟨⟨y * b, by simpa [mem_U] using b_unit⟩, (b : Matrix n n ℂ)⁻¹,
    IsBorelMatrix.inv ⟨b_tri, GeneralLinearGroup.det_ne_zero b⟩, by simp⟩
end OpenFlagOrbit

/-!
## Integrals of densities over unitary groups

Both directions of the inequality `New.lintegral_openOrbit_le` give an integral formula for complex
valued densities on the flags of `GL n ℂ`.
-/

section UnitaryIntegrals

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.U

variable {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ}
/-- Let `o` be injective, `B` its triangular group, `f` a real density on flags and `x`
invertible. Then the integral of the positive part of `g ↦ f (x * g)` over `U(ε)` is that of the
positive part of `f` over `U(n) ∩ x U(ε) B`. -/
lemma lintegral_mul_left_eq_setLIntegral_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {f : Matrix n n ℂ → ℝ} (hf : IsFlagDensity o f) (x : GL n ℂ) :
    ∫⁻ g : USign ε, ENNReal.ofReal (f (x * g)) =
      ∫⁻ k in {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o},
        ENNReal.ofReal (f k) := by
  classical
  have h_meas : MeasurableSet {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o} :=
    ((isOpen_openOrbit ε o).preimage (by fun_prop)).measurableSet
  have h_mem (g : USign ε) : (x : Matrix n n ℂ) * g ∈ openOrbit 1 o := mem_openOrbit_one o (x * g)
  have hf_translate : IsFlagDensity o fun y : Matrix n n ℂ ↦ f (x * y) :=
    fun y b hb ↦ by simpa [mul_assoc] using hf (x * y) b hb
  rw [← lintegral_indicator h_meas]
  apply le_antisymm
  · simpa [h_mem, Set.indicator] using lintegral_openOrbit_le ho 1 ε x f hf
  · simpa [h_mem, Set.indicator, ← mul_assoc] using lintegral_openOrbit_le ho ε 1 x⁻¹ _ hf_translate

/-- Let `o` be injective, `F` a density on flags that is continuous on `GL n ℂ`, and `x`
invertible. Then `g ↦ F (x * g)` is integrable on `U(ε)`. -/
lemma integrable_mul_left_of_isFlagDensity (ho : o.Injective) (ε : n → ℤˣ) {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    Integrable fun g : USign ε ↦ F (x * g) := by
  -- The integral of `‖F (x * g)‖` equals an integral over a part of the compact group `U(n)`.
  have h_norm : IsFlagDensity o fun y : Matrix n n ℂ ↦ ‖F y‖ :=
    fun y b hb ↦ by simp [hF_density y b hb]
  have int_K : Integrable fun k : USign (1 : n → ℤˣ) ↦ F k :=
    DiscreteSeries.integrable_of_compactSpace (hF_cont.comp' continuous_subtype_val)
  refine ⟨(hF_cont.comp' (f := fun g : USign ε ↦ x * g) (by fun_prop)).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, ← ofReal_norm, lintegral_mul_left_eq_setLIntegral_openOrbit ho ε h_norm]
    using int_K.restrict.hasFiniteIntegral

/-- Let `o` be injective, `B` its triangular group, `F` a density on flags that is continuous on
`GL n ℂ`, and `x` invertible. Then the integral of `g ↦ F (x * g)` over `U(ε)` is that of `F` over
`U(n) ∩ x U(ε) B`. -/
lemma integral_mul_left_eq_setIntegral_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {F : Matrix n n ℂ → ℂ} (hF_density : IsFlagDensity o F)
    (hF_cont : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    ∫ g : USign ε, F (x * g) =
      ∫ k in {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o}, F k := by
  have int_K : Integrable fun k : USign (1 : n → ℤˣ) ↦ F k :=
    DiscreteSeries.integrable_of_compactSpace (hF_cont.comp' continuous_subtype_val)
  have int_G := integrable_mul_left_of_isFlagDensity ho ε hF_density hF_cont x
  -- Test against real linear forms `φ`, and split `φ ∘ F` into its positive and negative parts.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_
  have hφ (ψ : ℂ →L[ℝ] ℝ) : IsFlagDensity o fun y : Matrix n n ℂ ↦ ψ (F y) :=
    fun y b hb ↦ by simp only [hF_density y b hb, map_smul]
  rw [← φ.integral_comp_comm int_G, ← φ.integral_comp_comm int_K.restrict,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (φ.integrable_comp int_G),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (φ.integrable_comp int_K.restrict),
    lintegral_mul_left_eq_setLIntegral_openOrbit ho ε (hφ φ),
    lintegral_mul_left_eq_setLIntegral_openOrbit ho ε (f := fun y ↦ -φ (F y)) (hφ (-φ))]

/-- Let `o` be injective and `F` a density on flags that is continuous on `GL n ℂ`. Then its
integral over `U(n)` is invariant under left translation by any invertible matrix. -/
lemma integral_unitary_mul_left_of_density (ho : o.Injective) {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    ∫ k : USign (1 : n → ℤˣ), F (x * k) = ∫ k : USign (1 : n → ℤˣ), F k := by
  have h_mem (k : USign (1 : n → ℤˣ)) : (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit 1 o := by
    simpa using mem_openOrbit_one o (x⁻¹ * k)
  simp [integral_mul_left_eq_setIntegral_openOrbit ho 1 hF_density hF_cont, h_mem]

end UnitaryIntegrals

/-!
## Densities on the flag variety of `K_ℂ`

The group `K = maxCompactU ε` is a product of two unitary groups, one for each sign, and the
invariance follows from the case of one unitary group by Fubini's theorem.
-/

section Densities

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

section

variable {a a' : Matrix (PosIndex ε) (PosIndex ε) ℂ} {b b' : Matrix (NegIndex ε) (NegIndex ε) ℂ}

theorem det_signBlocks : (signBlocks ε a b).det = a.det * b.det := by simp [signBlocks]

section

omit [Fintype n]

theorem signBlocks_one : signBlocks ε 1 1 = 1 := by simp [signBlocks]

omit [DecidableEq n] in
theorem conjTranspose_signBlocks : (signBlocks ε a b)ᴴ = signBlocks ε aᴴ bᴴ := by
  simp [signBlocks, fromBlocks_conjTranspose]

omit [DecidableEq n] in
/-- The entries of `signBlocks ε a b`: those of `a` or `b` at indices of equal sign, else zero. -/
theorem signBlocks_apply (i j : n) : signBlocks ε a b i j =
    if hi : ε i = 1 then if hj : ε j = 1 then a ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if hj : ε j = 1 then 0 else b ⟨i, hi⟩ ⟨j, hj⟩ := by
  by_cases hi : ε i = 1 <;> by_cases hj : ε j = 1 <;> simp [signBlocks, hi, hj]

end

/-- The matrix `signBlocks ε a b` lies in `blockDiagAlg ε`: its entries vanish at indices of
different sign. -/
theorem signBlocks_mem_blockDiagAlg : signBlocks ε a b ∈ blockDiagAlg ε :=
  mem_blockDiagAlg.2 fun i j h_ne ↦ by
    grind [signBlocks_apply, Int.units_eq_one_or (ε i), Int.units_eq_one_or (ε j)]

omit [Fintype n] in
theorem signBlocks_eq_one_iff : signBlocks ε a b = 1 ↔ a = 1 ∧ b = 1 := by
  rw [← signBlocks_one (ε := ε), signBlocks, signBlocks, Equiv.apply_eq_iff_eq, fromBlocks_inj]
  simp

/-- A block diagonal matrix with unitary blocks preserves the form `signMatrix ε = diag ε`. -/
theorem signBlocks_preserves_form (ha : aᴴ * a = 1) (hb : bᴴ * b = 1) :
    (signBlocks ε a b)ᴴ * signMatrix ε * signBlocks ε a b = signMatrix ε := by
  rw [mul_assoc, DiscreteSeries.mem_blockDiagAlg_iff_commute.1 signBlocks_mem_blockDiagAlg,
    ← mul_assoc,
    conjTranspose_signBlocks, signBlocks_mul, ha, hb, signBlocks_one, one_mul]

/-- A block diagonal matrix is invertible and triangular for the order `o` if both blocks are. -/
theorem isBorelMatrix_signBlocks {o : n → ℤ} (ha : IsBorelMatrix (fun i : PosIndex ε ↦ o i) a)
    (hb : IsBorelMatrix (fun i : NegIndex ε ↦ o i) b) : IsBorelMatrix o (signBlocks ε a b) := by
  obtain ⟨ha_tri, ha_det⟩ := ha
  obtain ⟨hb_tri, hb_det⟩ := hb
  refine ⟨fun i j h_lt ↦ ?_, by simp [det_signBlocks, ha_det, hb_det]⟩
  rw [signBlocks_apply]
  split_ifs
  exacts [ha_tri h_lt, rfl, rfl, hb_tri h_lt]

omit [DecidableEq n] in
/-- The product `diagChar w m = ∏ i, m i i ^ w i` of a block diagonal matrix splits over the two
blocks. -/
theorem diagChar_signBlocks (w : n → ℤ) : diagChar w (signBlocks ε a b) =
    diagChar (fun i : PosIndex ε ↦ w i) a * diagChar (fun i : NegIndex ε ↦ w i) b := by
  simp [diagChar, ← (Equiv.sumCompl fun i : n ↦ ε i = 1).prod_comp, signBlocks]

end

/-- Every matrix in `blockDiagAlg ε` (entries vanish at indices of different sign) has the form
`signBlocks ε a b`. -/
theorem exists_eq_signBlocks {y : Matrix n n ℂ} (hy : y ∈ blockDiagAlg ε) :
    ∃ (a : Matrix (PosIndex ε) (PosIndex ε) ℂ) (b : Matrix (NegIndex ε) (NegIndex ε) ℂ),
      y = signBlocks ε a b := by
  refine ⟨y.toBlock (ε · = 1) (ε · = 1), y.toBlock (¬ε · = 1) (¬ε · = 1), ext fun i j ↦ ?_⟩
  grind [signBlocks_apply, toBlock_apply, mem_blockDiagAlg.1 hy i j]

/-- The homomorphism `U(p) × U(q) → K = maxCompactU ε` that puts two unitary matrices on the
diagonal; `p` and `q` count the indices of sign `1` and `-1`. -/
noncomputable def signBlocksHom (ε : n → ℤˣ) :
    USign (1 : PosIndex ε → ℤˣ) × USign (1 : NegIndex ε → ℤˣ) →* maxCompactU ε :=
  MonoidHom.mk'
    (fun u ↦ ⟨U.of IsHermitianInvolution.isUnit (signBlocks ε u.1 u.2)
        (signBlocks_preserves_form (by simpa using mem_U.1 u.1.2) (by simpa using mem_U.1 u.2.2)),
      mem_maxCompactU.2 signBlocks_mem_blockDiagAlg⟩)
    fun u v ↦ Subtype.ext <| Subtype.ext <| Units.ext (by simp [signBlocks_mul])

theorem coe_signBlocksHom (u : USign (1 : PosIndex ε → ℤˣ)) (v : USign (1 : NegIndex ε → ℤˣ)) :
    (signBlocksHom ε (u, v) : Matrix n n ℂ) = signBlocks ε u v := rfl

theorem continuous_signBlocksHom : Continuous (signBlocksHom ε) := by
  rw [continuous_induced_rng, continuous_U_iff_matrix]
  exact continuous_signBlocks (by fun_prop) (by fun_prop)

/-- Every element of `K = maxCompactU ε` is block diagonal with unitary blocks. -/
theorem signBlocksHom_surjective : Function.Surjective (signBlocksHom ε) := by
  intro k
  obtain ⟨a, b, hk : (k : Matrix n n ℂ) = signBlocks ε a b⟩ :=
    exists_eq_signBlocks (mem_maxCompactU.1 k.prop)
  have h_unitary : signBlocks ε (aᴴ * a) (bᴴ * b) = 1 := by
    rw [← signBlocks_mul, ← conjTranspose_signBlocks, ← hk, ← maxCompactU.coe_inv,
      nonsing_inv_mul _ (by simp [GeneralLinearGroup.det_ne_zero])]
  obtain ⟨ha, hb⟩ := signBlocks_eq_one_iff.1 h_unitary
  refine ⟨(U.of IsHermitianInvolution.isUnit a (by simpa using ha),
    U.of IsHermitianInvolution.isUnit b (by simpa using hb)), ?_⟩
  ext : 3
  simp [coe_signBlocksHom, hk]

/-- The map `U(p) × U(q) → K = maxCompactU ε`, `(a, b) ↦ signBlocks ε a b`, carries the product of
the Haar measures of mass one to the Haar measure `haarK ε` of mass one. -/
theorem measurePreserving_signBlocksHom :
    MeasurePreserving (signBlocksHom ε) (volume.prod volume) (haarK ε) :=
  MonoidHom.measurePreserving continuous_signBlocksHom signBlocksHom_surjective (by simp)

/-- Fubini's theorem on `K = maxCompactU ε ≃ U(p) × U(q)`: the integral of a continuous function
over `K` is the double integral over the unitary blocks. -/
theorem integral_haarK_eq_integral_signBlocksHom {φ : maxCompactU ε → ℂ} (hφ : Continuous φ) :
    ∫ k : maxCompactU ε, φ k ∂haarK ε = ∫ u : USign (1 : PosIndex ε → ℤˣ),
      ∫ v : USign (1 : NegIndex ε → ℤˣ), φ (signBlocksHom ε (u, v)) :=
  (measurePreserving_signBlocksHom.fubini (DiscreteSeries.integrable_of_compactSpace hφ)).right.symm

omit [DecidableEq n] in
/-- Let `p` select the indices of one sign. On these indices `-2 ρ_c`, minus the sum of the compact
roots (those `e i - e j` with `ε i = ε j`) positive for `l`, is the sum `2 ρ` of all roots of the
block positive for `-l`. -/
theorem twoRho_subtype (l : n → ℤ) {p : n → Prop} [DecidablePred p]
    (hp : ∀ i j : n, p i → (p j ↔ ε i = ε j)) :
    twoRho (fun i : {i : n // p i} ↦ (-l) i) ⊤ =
      fun i : {i : n // p i} ↦ (-twoRho l fun i j : n ↦ ε i = ε j) i := by
  ext i
  have h_class (j : n) : ε i = ε j ↔ p j := (hp i j i.prop).symm
  have h_card (q : n → Prop) [DecidablePred q] :
      #{j : {i : n // p i} | q j} = #{j : n | ε i = ε j ∧ q j} :=
    card_bij (fun j _ ↦ (j : n)) (by simp +contextual [h_class, Subtype.property]) (by simp)
      (by simp +contextual [h_class])
  simp [twoRho, ← h_card]

/-- Let `K_ℂ` be the group of invertible matrices in `blockDiagAlg ε` (entries vanish at indices of
different sign), let `K = maxCompactU ε` be its unitary subgroup with Haar measure `haarK ε`, and
let `l` have distinct entries. Let `B_K` be the subgroup of `K_ℂ` of matrices upper triangular in
the order of decreasing `l`, and let `2 ρ_c` be the sum of the compact roots (those `e i - e j` with
`ε i = ε j`) positive for `l`. If `F` is continuous on `K_ℂ` and
`F (y * b) = |∏ i, b i i ^ (-2 ρ_c) i| ^ 2 * F y` for `y` in `K_ℂ` and `b` in `B_K`, then the
integral of `F (x * k)` over `K` equals that of `F k`, for all `x` in `K_ℂ`.

Classically this invariance follows from the Iwasawa decomposition `K_ℂ = K B_K` and the form
`dk d_r b` of the Haar measure of `K_ℂ`; here the invariance is proved block by block, by Fubini's
theorem and `integral_unitary_mul_left_of_density`, without using the Haar measure of `K_ℂ`. -/
theorem integral_haarK_mul_left_of_density {l : n → ℤ} (hl : l.Injective) {F : Matrix n n ℂ → ℂ}
    (hF_cont : ContinuousOn F {y : Matrix n n ℂ | y ∈ blockDiagAlg ε ∧ y.det ≠ 0})
    (hF_borel : ∀ y ∈ blockDiagAlg ε, y.det ≠ 0 → ∀ b ∈ blockDiagAlg ε, IsBorelMatrix (-l) b →
      F (y * b) = ‖diagChar (-twoRho l fun i j : n ↦ ε i = ε j) b‖ ^ 2 * F y)
    {x : Matrix n n ℂ} (hx_mem : x ∈ blockDiagAlg ε) (hx_det : x.det ≠ 0) :
    ∫ k : maxCompactU ε, F (x * k) ∂haarK ε = ∫ k : maxCompactU ε, F k ∂haarK ε := by
  -- Let `f y z` be `F` at the matrix with blocks `y`, `z`. It is a density in each variable (for
  -- the orders `op`, `oq` that `-l` induces on the blocks), and the integral over `K` is the double
  -- integral over the unitary groups `Up`, `Uq` of the blocks.
  let f (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) : ℂ := F (signBlocks ε y z)
  let Up : Subgroup (GL (PosIndex ε) ℂ) := USign 1
  let Uq : Subgroup (GL (NegIndex ε) ℂ) := USign 1
  let op (i : PosIndex ε) : ℤ := (-l) i
  let oq (i : NegIndex ε) : ℤ := (-l) i
  have h_det (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) : (signBlocks ε y z).det ≠ 0 := by
    simp [det_signBlocks, GeneralLinearGroup.det_ne_zero]
  have hf_cont : Continuous f.uncurry :=
    hF_cont.comp_continuous (by fun_prop) fun (y, z) ↦ ⟨signBlocks_mem_blockDiagAlg, h_det y z⟩
  have sign_pos (i j : n) (hi : ε i = 1) : ε j = 1 ↔ ε i = ε j := by grind
  have sign_neg (i j : n) (hi : ¬ε i = 1) : ¬ε j = 1 ↔ ε i = ε j := by
    grind [Int.units_eq_one_or (ε i), Int.units_eq_one_or (ε j)]
  have h_inj : (-l).Injective := neg_injective.comp hl
  -- The rule for `F` on block matrices; on each block `-2 ρ_c` is the `2 ρ` of the block.
  have h_rule (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ)
      {s : Matrix (PosIndex ε) (PosIndex ε) ℂ} {t : Matrix (NegIndex ε) (NegIndex ε) ℂ}
      (hs : IsBorelMatrix op s) (ht : IsBorelMatrix oq t) :
      F (signBlocks ε (y * s) (z * t)) =
        ‖diagChar (twoRho op ⊤) s * diagChar (twoRho oq ⊤) t‖ ^ 2 * f y z := by
    rw [twoRho_subtype l sign_pos, twoRho_subtype l sign_neg, ← signBlocks_mul,
      ← diagChar_signBlocks]
    exact hF_borel _ signBlocks_mem_blockDiagAlg (h_det y z) _ signBlocks_mem_blockDiagAlg
      (isBorelMatrix_signBlocks hs ht)
  have h_pos (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) :
      ∫ u : Up, f (y * u) z = ∫ u : Up, f u z := by
    have density : IsFlagDensity op fun s ↦ F (signBlocks ε s z) := fun y' s hs ↦ by
      simpa [diagChar] using h_rule y' z hs ⟨blockTriangular_one, by simp⟩
    exact integral_unitary_mul_left_of_density (h_inj.comp Subtype.val_injective) density
      (hf_cont.uncurry_right z) y
  have h_neg (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) :
      ∫ v : Uq, f y (z * v) = ∫ v : Uq, f y v := by
    have density : IsFlagDensity oq fun t ↦ F (signBlocks ε y t) := fun z' t ht ↦ by
      simpa [diagChar] using h_rule y z' ⟨blockTriangular_one, by simp⟩ ht
    exact integral_unitary_mul_left_of_density (h_inj.comp Subtype.val_injective) density
      (hf_cont.uncurry_left y) z
  have h_fubini (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) :
      ∫ k : maxCompactU ε, F (signBlocks ε y z * k) ∂haarK ε =
        ∫ u : Up, ∫ v : Uq, f (y * u) (z * v) := by
    have h_cont : Continuous fun k : maxCompactU ε ↦ F (signBlocks ε y z * k) := by
      refine hF_cont.comp_continuous (by fun_prop) fun k ↦ ⟨?_, ?_⟩
      · exact mul_mem signBlocks_mem_blockDiagAlg (mem_maxCompactU.1 k.prop)
      · simp [h_det, GeneralLinearGroup.det_ne_zero]
    simp [integral_haarK_eq_integral_signBlocksHom h_cont, coe_signBlocksHom, signBlocks_mul, f, Up,
      Uq]
  have h_swap (y : GL (PosIndex ε) ℂ) :
      ∫ u : Up, ∫ v : Uq, f (y * u) v = ∫ v : Uq, ∫ u : Up, f (y * u) v :=
    integral_integral_swap (DiscreteSeries.integrable_of_compactSpace (by fun_prop))
  obtain ⟨a, b, rfl⟩ := exists_eq_signBlocks hx_mem
  obtain ⟨⟨y, rfl⟩, ⟨z, rfl⟩⟩ : IsUnit a ∧ IsUnit b := by
    simpa [det_signBlocks, isUnit_iff_isUnit_det] using hx_det
  calc _ = ∫ u : Up, ∫ v : Uq, f (y * u) (z * v) := h_fubini y z
    _ = ∫ u : Up, ∫ v : Uq, f (1 * u) v := by simp only [h_neg, h_swap, h_pos]
    _ = ∫ k : maxCompactU ε, F k ∂haarK ε := by simpa [signBlocks_one] using (h_fubini 1 1).symm

end Densities

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.Set end GRHReadable.Set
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

omit [DecidableEq n] in
/-- For an integer vector `l`, the sum `2ρ = twoRho l ⊤` of all roots that are positive for `l` has
its entries in the strict order of those of `l`. -/
theorem twoRho_lt_twoRho {l : n → ℤ} {a b : n} (hab : l a < l b) : twoRho l ⊤ a < twoRho l ⊤ b := by
  -- both sides are sums of signs of differences of entries of `l`; compare them term by term
  have h_sum (i : n) : twoRho l ⊤ i =
      ∑ j : n, ((if l j < l i then 1 else 0) - (if l i < l j then 1 else 0)) := by
    simp [twoRho, ← sum_boole, sum_sub_distrib]
  rw [h_sum, h_sum]
  exact sum_lt_sum (fun j _ ↦ by split_ifs <;> lia) ⟨a, mem_univ a, by split_ifs <;> lia⟩

/-! ### Analyticity of the coefficient -/

/-- Let `a` be analytic at the matrix `g` with `(a g)⁻¹ g` accretive (positive definite Hermitian
part). Then the integrand of `New.HCParam.flenstedJensen l (a x) ((a x)⁻¹ * x)`, made of the
products of principal minors `weightMinors` of weights `Λ = l.lowestKType` and `-(λ + ρ)`, is an
analytic family in `x` near `g`: it is given by an analytic function with values in `C(K, ℂ)`,
`K = maxCompactU ε` being the compact group `U(diag ε) ∩ U(n)`. -/
theorem isAnalyticFamily_flenstedJensen (l : HCParam ε) {g : Matrix n n ℂ}
    {a : Matrix n n ℂ → Matrix n n ℂ} (ha : AnalyticAt ℂ a g)
    (h_acc : ((a g)⁻¹ * g).IsAccretive) :
    IsAnalyticFamily
      (fun (x : Matrix n n ℂ) (k : maxCompactU ε) ↦
        weightMinors l.lowestKType (a x * k) * conj (weightMinors l.lowestKType k) /
          weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * ((a x)⁻¹ * x) * k))
      g := by
  obtain ⟨ha_det, -⟩ : (a g).det ≠ 0 ∧ g.det ≠ 0 := by simpa using h_acc.det_ne_zero
  -- The integrand is an analytic function `Θ` of `x` and the pair `(k, kᴴ)`.
  let Θ : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ → ℂ := fun (x, y, z) ↦
    weightMinors l.lowestKType (a x * y) * weightMinors l.lowestKType z /
      weightMinors (-paramAddRho l) (z * ((a x)⁻¹ * x) * y)
  simp only [conj_weightMinors]
  refine IsAnalyticFamily.of_analyticAt (by fun_prop) Θ
    (ι := fun k : maxCompactU ε ↦ ((k : Matrix n n ℂ), (k : Matrix n n ℂ)ᴴ)) fun k ↦ ?_
  have hz : ((k : Matrix n n ℂ)ᴴ * ((a g)⁻¹ * g) * k).IsAccretive :=
    h_acc.conjTranspose_mul_mul (GeneralLinearGroup.det_ne_zero _)
  -- The side conditions of `fun_prop` are the nonvanishing of minors and determinants; `det_mul`
  -- is applied only where it does not hide the product in `hz`.
  fun_prop (disch := simp [ha_det, hz, hz.det_ne_zero, -det_mul, det_mul (a g),
    GeneralLinearGroup.det_ne_zero])

/-- For all signs ε and integer vectors l = 2λ, the function c_λ = `l.dsCoeff`, Flensted-Jensen's
integral with the block diagonal part of the matrix as factor, is complex analytic at every point
g of U(diag ε). -/
theorem HCParam.analyticAt_dsCoeff (g : USign ε) : AnalyticAt ℂ l.dsCoeff g := by
  -- Differentiate under the integral sign, with the block diagonal part as the analytic factor.
  unfold HCParam.dsCoeff HCParam.flenstedJensen
  exact ((isAnalyticFamily_flenstedJensen l (a := fun x ↦ blockDiagPart ε x) (by fun_prop)
    (isAccretive_blockDiagPart_inv_mul g).2).analyticAt_integral (haarK ε)).div_const

-- `grind` may use that `2ρ` is ordered as `l` wherever two entries of `λ + ρ` occur.
grind_pattern twoRho_lt_twoRho => paramAddRho l a, paramAddRho l b

/-! ### Dominance of the weights -/

section

omit [DecidableEq n]

/-- For a parameter `l = 2λ` of gap `h`, the entries of `λ + ρ = paramAddRho l`, with ρ the half sum
of the roots positive for `l`, are ordered as those of `l`. -/
theorem HCParam.HasGap.paramAddRho_lt_iff {h : ℕ} (hl : l.HasGap h) {i j : n} :
    paramAddRho l i < paramAddRho l j ↔ l i < l j := by
  grind [paramAddRho, HasGap]

/-- For a parameter `l = 2λ` of gap `h`, the weight `-(λ + ρ)` is dominant for the order `l` with
all signs equal: its entries decrease as those of `l` increase. -/
theorem HCParam.HasGap.isKDominant_neg_paramAddRho {h : ℕ} (hl : l.HasGap h) :
    IsKDominant 1 l (-paramAddRho l) := by
  simp_all [IsKDominant, hl.paramAddRho_lt_iff, le_of_lt]

/-- For a parameter l = 2λ of gap h, the weight Λ = λ+ρ−2ρ_c, with 2ρ_c the sum of the roots
e_i − e_j with ε_i = ε_j that are positive for l, is K-dominant for the order −l: Λ_j ≤ Λ_i whenever
ε_i = ε_j and l_j < l_i. -/
theorem HCParam.HasGap.isKDominant_lowestKType {h : ℕ} (hl : l.HasGap h) :
    IsKDominant ε (-l) l.lowestKType := by
  intro i j h_sign (h_lt : -l i < -l j)
  -- The entries of `l` are distinct and of one parity, so the numbers `l a` and `l a - 1` are all
  -- distinct, and at most `l i - l j` of them lie in `Ico (l j) (l i)`.
  let s : Finset (n × Fin 2) := {x | l x.1 - x.2 ∈ Ico (l j) (l i)}
  have h_card : #s ≤ #(Ico (l j) (l i)) :=
    card_le_card_of_injOn (fun x ↦ l x.1 - x.2) (by grind [Set.MapsTo]) fun _ ↦ by grind [HasGap]
  have h_count : (#s : ℤ) = ∑ a : n,
      ((if l j ≤ l a ∧ l a < l i then 1 else 0) + (if l j < l a ∧ l a ≤ l i then 1 else 0)) := by
    simp [s, ← sum_boole, Fintype.sum_prod_type]
  have h_value (m : n) : 2 * l.lowestKType m - l m =
      twoRho l (fun a b ↦ ε a ≠ ε b) m - twoRho l (fun a b ↦ ε a = ε b) m := by
    linarith [two_mul_lowestKType hl m]
  -- `2 * l.lowestKType - l` is a difference of `twoRho` terms. To its value at `j` less its value
  -- at `i`, each index `a` contributes at most the number of `l a`, `l a - 1` in that interval.
  have h_diff : 2 * l.lowestKType j - l j - (2 * l.lowestKType i - l i) ≤ #s := by
    simp only [h_value, twoRho, h_count, ← sum_boole, h_sign, ← sum_sub_distrib]
    refine sum_le_sum fun a _ ↦ ?_
    lia
  grind [Int.card_Ico]

end

/-! ### The splitting integral -/

/-- The function `F(y) = m_Λ(p y) · conj m_Λ(q y) / m_{λ+ρ}(yᴴ qᴴ g⁻¹ p y)`, written in `r = qᴴ`
so that it depends holomorphically on the pair `(p, r)`. Here `l = 2λ`, `Λ = l.lowestKType` and
`m_w = weightMinors w` is the product of principal minors of weight `w`. -/
noncomputable def HCParam.splittingIntegrand (l : HCParam ε) (g p r y : Matrix n n ℂ) : ℂ :=
  weightMinors l.lowestKType (p * y) * weightMinors l.lowestKType (yᴴ * r) /
    weightMinors (paramAddRho l) (yᴴ * (r * g⁻¹ * p) * y)

/-- The integral `I(p, r)` of `splittingIntegrand` over `K = U(diag ε) ∩ U(n)` for its Haar measure
`haarK ε` of mass one, as a function of the pair `(p, r)`, where `r` stands for `qᴴ`. -/
noncomputable def HCParam.splittingIntegral (l : HCParam ε) (g : Matrix n n ℂ)
    (pr : Matrix n n ℂ × Matrix n n ℂ) : ℂ :=
  ∫ k : maxCompactU ε, l.splittingIntegrand g pr.1 pr.2 (k : Matrix n n ℂ) ∂haarK ε

/-- For a matrix `a` with `a⁻¹ g` accretive, Flensted-Jensen's normalised integral at `(a, a⁻¹ g)`
is the integral `I(a, 1) = l.splittingIntegral g (a, 1)` divided by
`Λ.kTypeNormSq = ∫_K |m_Λ|²`, where `Λ = l.lowestKType`. -/
theorem flenstedJensen_eq_splittingIntegral {g a : Matrix n n ℂ} (ha_acc : (a⁻¹ * g).IsAccretive) :
    l.flenstedJensen a (a⁻¹ * g) = l.splittingIntegral g (a, 1) / l.lowestKType.kTypeNormSq := by
  obtain ⟨ha_det, -⟩ : a.det ≠ 0 ∧ g.det ≠ 0 := by simpa using ha_acc.det_ne_zero
  have h_inv (k : maxCompactU ε) :
      ((k : Matrix n n ℂ)ᴴ * (a⁻¹ * g) * k)⁻¹ = (k : Matrix n n ℂ)ᴴ * (1 * g⁻¹ * a) * k := by
    simp [← maxCompactU.coe_inv, Matrix.mul_inv_rev, ha_det, mul_assoc]
  simp only [flenstedJensen, HCParam.splittingIntegral, HCParam.splittingIntegrand,
    weightMinors_neg (ha_acc.conjTranspose_mul_mul (GeneralLinearGroup.det_ne_zero _)).det_ne_zero,
    h_inv, conj_weightMinors, mul_one]

lemma DiscreteSeries.conjTranspose_mem_blockDiagAlg {X : Matrix n n ℂ} (hX : X ∈ blockDiagAlg ε) :
    Xᴴ ∈ blockDiagAlg ε :=
  mem_blockDiagAlg.2 fun i j hij ↦ by simp [mem_blockDiagAlg.1 hX j i hij.symm]

/-- The adjoint of an invertible matrix that is lower triangular for the order `o` is invertible
and upper triangular for `o`. -/
lemma DiscreteSeries.isBorelMatrix_conjTranspose {o : n → ℤ} {X : Matrix n n ℂ}
    (hX : IsBorelMatrix (-o) X) : IsBorelMatrix o Xᴴ :=
  ⟨fun i j hij ↦ by simp [hX.left (neg_lt_neg hij)], by simpa using hX.right⟩

/-- Let `l = 2λ` be a parameter of some gap `h` (distinct entries congruent to `card n - 1` mod 2).
Let `F = l.splittingIntegrand g p r` be the function
`F(y) = m_Λ(p y) · conj m_Λ(q y) / m_{λ+ρ}(yᴴ qᴴ g⁻¹ p y)`,
written with `r = qᴴ`, where `Λ = l.lowestKType` and `m_w` is the product of principal
minors of weight `w`. If `r g⁻¹ p` is accretive and `y` is invertible, then
`F(y b) = |b^(-2ρ_c)|² F(y)` for every invertible block diagonal `b` (commuting with diag ε) that is
upper triangular in the order of decreasing `l`, so `F` is a density. Here `2ρ_c` is the sum of the
compact positive roots (the roots e_i − e_j with `ε i = ε j` that are positive for `l`), and
`b^w = diagChar w b` is ∏ b_ii^(w_i). -/
theorem splittingIntegrand_mul_borel {h : ℕ} (hl : l.HasGap h) {g p r y b : Matrix n n ℂ}
    (h_acc : (r * g⁻¹ * p).IsAccretive) (hy : y.det ≠ 0)
    (hb_mem : b ∈ blockDiagAlg ε) (hb : IsBorelMatrix (-l) b) :
    l.splittingIntegrand g p r (y * b) =
      ‖diagChar (-twoRho l fun i j : n ↦ ε i = ε j) b‖ ^ 2 * l.splittingIntegrand g p r y := by
  -- Each of the three products of minors in `F` is multiplied by a character of `b` (or `bᴴ`).
  have h_inj : (-l).Injective := hl.neg.injective
  have h_low : IsKDominant ε (-l) l.lowestKType := hl.isKDominant_lowestKType
  have h_rho : IsKDominant ε (-l) (paramAddRho l) :=
    fun i j _ hij ↦ (hl.paramAddRho_lt_iff.2 (neg_lt_neg_iff.1 hij)).le
  obtain ⟨⟨hr, -⟩, hp⟩ : (r.det ≠ 0 ∧ g.det ≠ 0) ∧ p.det ≠ 0 := by simpa using h_acc.det_ne_zero
  have hz : (yᴴ * (r * g⁻¹ * p) * y).det ≠ 0 := (h_acc.conjTranspose_mul_mul hy).det_ne_zero
  have hzb : (yᴴ * (r * g⁻¹ * p) * y * b).det ≠ 0 :=
    (det_mul _ b).trans_ne (mul_ne_zero hz hb.right)
  have hb'_mem : bᴴ ∈ blockDiagAlg ε := conjTranspose_mem_blockDiagAlg hb_mem
  have hb_adj : IsBorelMatrix (- -l) bᴴ := isBorelMatrix_conjTranspose (by rwa [neg_neg])
  have h_adj (w : n → ℤ) : diagChar w bᴴ = conj (diagChar w b) := by simp [diagChar]
  -- The rule `m_w(b' z b) = b'^w b^w m_w(z)` for `b'` lower and `b` upper triangular, applied to
  -- each of the three factors.
  have h_p_factor : weightMinors l.lowestKType (p * (y * b)) =
      weightMinors l.lowestKType (p * y) * diagChar l.lowestKType b := by
    rw [← mul_assoc, h_low.weightMinors_mul_borel h_inj (by simp [hp, hy]) hb_mem hb]
  have h_r_factor : weightMinors l.lowestKType ((y * b)ᴴ * r) =
      conj (diagChar l.lowestKType b) * weightMinors l.lowestKType (yᴴ * r) := by
    rw [conjTranspose_mul, mul_assoc,
      h_low.weightMinors_oppBorel_mul h_inj (by simp [hr, hy]) hb'_mem hb_adj, h_adj]
  have h_denom : weightMinors (paramAddRho l) ((y * b)ᴴ * (r * g⁻¹ * p) * (y * b)) =
      conj (diagChar (paramAddRho l) b) * (weightMinors (paramAddRho l) (yᴴ * (r * g⁻¹ * p) * y) *
        diagChar (paramAddRho l) b) := by
    rw [← h_rho.weightMinors_mul_borel h_inj hz hb_mem hb, ← h_adj,
      ← h_rho.weightMinors_oppBorel_mul h_inj hzb hb'_mem hb_adj]
    simp only [conjTranspose_mul, mul_assoc]
  -- The characters combine because `Λ = (λ + ρ) - 2 ρ_c` with `λ + ρ = paramAddRho l`.
  have h_char : diagChar l.lowestKType b =
      diagChar (paramAddRho l) b * diagChar (-twoRho l fun i j ↦ ε i = ε j) b := by
    simp [lowestKType, zpow_sub₀, hb.diag_ne_zero h_inj, div_eq_mul_inv, prod_mul_distrib, diagChar]
  have h_ne : diagChar (paramAddRho l) b ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (hb.diag_ne_zero h_inj i)
  simp only [HCParam.splittingIntegrand, h_p_factor, h_r_factor, h_denom, h_char, map_mul,
    ← Complex.mul_conj']
  field_simp [h_ne, (map_ne_zero conj).2 h_ne]

/-- Invariance: for a parameter `l` of gap `h`, a matrix `r g⁻¹ p` that is accretive and an
invertible block diagonal `x`, one has `I(p x, xᴴ r) = I(p, r)`, where
`I = l.splittingIntegral g` and a matrix `z` is accretive if `z + zᴴ` is positive definite. -/
theorem splittingIntegral_mul_conjTranspose_mul {h : ℕ} (hl : l.HasGap h) {g p r x : Matrix n n ℂ}
    (h_acc : (r * g⁻¹ * p).IsAccretive) (hx_mem : x ∈ blockDiagAlg ε) (hx_det : x.det ≠ 0) :
    l.splittingIntegral g (p * x, xᴴ * r) = l.splittingIntegral g (p, r) := by
  obtain ⟨⟨hr, -⟩, hp⟩ : (r.det ≠ 0 ∧ g.det ≠ 0) ∧ p.det ≠ 0 := by simpa using h_acc.det_ne_zero
  have h_cont : ContinuousOn (l.splittingIntegrand g p r) {y | y ∈ blockDiagAlg ε ∧ y.det ≠ 0} := by
    rintro y ⟨-, hy⟩
    have hz : (yᴴ * (r * g⁻¹ * p) * y).IsAccretive := h_acc.conjTranspose_mul_mul hy
    have h_minors (w : n → ℤ) {u : Matrix n n ℂ → Matrix n n ℂ} (hu : Continuous u)
        (hu_det : (u y).det ≠ 0) : ContinuousAt (fun y ↦ weightMinors w (u y)) y :=
      (analyticAt_weightMinors hu_det).continuousAt.comp hu.continuousAt
    exact ContinuousAt.continuousWithinAt (.div
      (.mul (h_minors _ (u := (p * ·)) (by fun_prop) (by simp [hp, hy]))
        (h_minors _ (u := (·ᴴ * r)) (by fun_prop) (by simp [hr, hy])))
      (h_minors _ (by fun_prop) hz.det_ne_zero) (hz.weightMinors_ne_zero _))
  -- Replacing `(p, r)` by `(p x, xᴴ r)` replaces `F(y)` by `F(x y)`.
  have h_shift (y : Matrix n n ℂ) :
      l.splittingIntegrand g (p * x) (xᴴ * r) y = l.splittingIntegrand g p r (x * y) := by
    simp only [HCParam.splittingIntegrand, conjTranspose_mul, mul_assoc]
  simpa only [HCParam.splittingIntegral, h_shift] using
    integral_haarK_mul_left_of_density hl.injective h_cont
      (fun y _ hy b hb_mem hb ↦ splittingIntegrand_mul_borel hl h_acc hy hb_mem hb) hx_mem hx_det

/-- The integral `I = HCParam.splittingIntegral l g` over `K` is complex analytic at each pair
`(p, r)` for which `r g⁻¹ p` is accretive. -/
theorem analyticAt_splittingIntegral {l : HCParam ε} {g p r : Matrix n n ℂ}
    (h_acc : (r * g⁻¹ * p).IsAccretive) :
    AnalyticAt ℂ (l.splittingIntegral g) (p, r) := by
  obtain ⟨⟨hr, -⟩, hp⟩ : (r.det ≠ 0 ∧ g.det ≠ 0) ∧ p.det ≠ 0 := by simpa using h_acc.det_ne_zero
  -- The integrand is an analytic function `Θ` of `(p, r)` and the pair `(k, kᴴ)`.
  let Θ : (Matrix n n ℂ × Matrix n n ℂ) × Matrix n n ℂ × Matrix n n ℂ → ℂ := fun ((p, r), y, z) ↦
    weightMinors l.lowestKType (p * y) * weightMinors l.lowestKType (z * r) /
      weightMinors (paramAddRho l) (z * (r * g⁻¹ * p) * y)
  refine (IsAnalyticFamily.of_analyticAt (by fun_prop) Θ
    (ι := fun k : maxCompactU ε ↦ ((k : Matrix n n ℂ), (k : Matrix n n ℂ)ᴴ))
    fun k ↦ ?_).analyticAt_integral _
  have hz : ((k : Matrix n n ℂ)ᴴ * (r * g⁻¹ * p) * k).IsAccretive :=
    h_acc.conjTranspose_mul_mul (GeneralLinearGroup.det_ne_zero _)
  -- The side conditions of `fun_prop` are the nonvanishing of minors and determinants; `det_mul`
  -- is applied only where it does not hide the product in `hz`.
  fun_prop (disch := simp [hp, hr, hz, hz.det_ne_zero, -det_mul, det_mul p, det_mul _ r,
    GeneralLinearGroup.det_ne_zero])

/-- Polarization: a complex linear form on pairs that vanishes at `(p Y, Yᴴ)` for all `Y` in a
complex subspace vanishes at `(p X, 0)` for each `X` in it, since `Y ↦ Yᴴ` is antilinear. -/
theorem apply_mul_zero_eq_zero_of_polarization {D : Matrix n n ℂ × Matrix n n ℂ →L[ℂ] ℂ}
    {S : Submodule ℂ (Matrix n n ℂ)} {p X : Matrix n n ℂ}
    (hD : ∀ Y ∈ S, D (p * Y, Yᴴ) = 0) (hX : X ∈ S) : D (p * X, 0) = 0 := by
  have h_sum : D (p * X, 0) + D (0, Xᴴ) = 0 := by simpa [← map_add] using hD X hX
  have h_pair : ((p * (Complex.I • X), (Complex.I • X)ᴴ) : Matrix n n ℂ × Matrix n n ℂ) =
      Complex.I • ((p * X, 0) - (0, Xᴴ)) := by simp
  have h_diff : D (p * X, 0) - D (0, Xᴴ) = 0 := by
    rw [← smul_eq_zero_iff_right Complex.I_ne_zero, ← map_sub, ← map_smul, ← h_pair]
    exact hD _ (S.smul_mem Complex.I hX)
  linear_combination (h_sum + h_diff) / 2

/-- Let `l` have gap `h`, let `p` be block diagonal for the signs and let `g⁻¹ p` be accretive.
Then the derivative at `(p, 1)` of `I = HCParam.splittingIntegral l g` vanishes at `(X, 0)` for
each block diagonal `X`. -/
theorem fderiv_splittingIntegral_eq_zero {l : HCParam ε} {h : ℕ} (hl : l.HasGap h)
    {g p X : Matrix n n ℂ} (hp : p ∈ blockDiagAlg ε) (h_acc : (g⁻¹ * p).IsAccretive)
    (hX : X ∈ blockDiagAlg ε) :
    fderiv ℂ (l.splittingIntegral g) (p, 1) (X, 0) = 0 := by
  have h_acc' : (1 * g⁻¹ * p).IsAccretive := by rwa [one_mul]
  have h_diff : DifferentiableAt ℂ (l.splittingIntegral g) (p, 1) :=
    (analyticAt_splittingIntegral h_acc').differentiableAt
  -- By invariance `I` is constant along `t ↦ (p x, xᴴ)`, `x = 1 + t Y`, for small real `t`.
  have h_real (Y : Matrix n n ℂ) (hY : Y ∈ (blockDiagAlg ε).toSubmodule) :
      fderiv ℂ (l.splittingIntegral g) (p, 1) (p * Y, Yᴴ) = 0 := by
    refine ((h_diff.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt (p * Y, Yᴴ)).unique
      ((hasDerivAt_const 0 (l.splittingIntegral g (p, 1))).congr_of_eventuallyEq ?_)
    have h_det : ∀ᶠ t : ℝ in nhds 0, (1 + t • Y).det ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by simp)
    filter_upwards [h_det] with t ht
    simpa [mul_add, star_trivial] using splittingIntegral_mul_conjTranspose_mul hl h_acc'
      (add_mem (one_mem _) ((blockDiagAlg ε).smul_mem hY (t : ℂ)) : 1 + t • Y ∈ blockDiagAlg ε) ht
  simpa [h_acc.det_ne_zero_and_inv_mul.1] using apply_mul_zero_eq_zero_of_polarization h_real
    (mul_mem (blockDiagAlg.inv_mem hp) hX : p⁻¹ * X ∈ blockDiagAlg ε)

/-! ### Independence of the splitting -/

/-- Independence of the splitting: let `l = 2λ` have gap `h` (distinct entries ≡ `card n - 1` mod 2,
`|λ i - λ j| ≥ h` when `ε i ≠ ε j`) and let `g` be any complex matrix. Then Flensted-Jensen's
integral `l.flenstedJensen a z = ∫_K m_Λ(ak) conj(m_Λ(k)) / m_{−λ−ρ}(kᴴzk) dk / ∫_K |m_Λ|²` at
`z = a⁻¹ g` is the same for all `a` commuting with `diag ε` with `a⁻¹ g` accretive (`z + zᴴ`
positive definite). -/
theorem flenstedJensen_eq_of_accretive {l : HCParam ε} {h : ℕ} (hl : l.HasGap h)
    {g a b : Matrix n n ℂ} (ha : a ∈ blockDiagAlg ε) (ha_acc : (a⁻¹ * g).IsAccretive)
    (hb : b ∈ blockDiagAlg ε) (hb_acc : (b⁻¹ * g).IsAccretive) :
    l.flenstedJensen b (b⁻¹ * g) = l.flenstedJensen a (a⁻¹ * g) := by
  -- The `p` that commute with the signs and make `g⁻¹ p` accretive form a convex set, and
  -- `p ↦ I(p, 1)` has derivative zero along it; so it is constant on the segment from `a` to `b`.
  have h_convex : Convex ℝ {p : Matrix n n ℂ | (g⁻¹ * p).IsAccretive} :=
    convex_iff_forall_pos.2 fun x hx y hy s t hs ht _ ↦ by
      simpa [IsAccretive, mul_add, add_mul, add_add_add_comm, star_trivial] using
        (hx.smul hs).add (hy.smul ht)
  have h_deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ l.splittingIntegral g (a + t • (b - a), 1)) 0 t := by
    have h_mem : a + t • (b - a) ∈ blockDiagAlg ε :=
      add_mem ha ((blockDiagAlg ε).smul_mem (sub_mem hb ha) (t : ℂ))
    have h_acc : (g⁻¹ * (a + t • (b - a))).IsAccretive := h_convex.add_smul_sub_mem
      ha_acc.det_ne_zero_and_inv_mul.2 hb_acc.det_ne_zero_and_inv_mul.2 ht
    have h_line : HasDerivAt (fun t : ℝ ↦ (a + t • (b - a), (1 : Matrix n n ℂ))) (b - a, 0) t := by
      simpa using (((hasDerivAt_id t).smul_const (b - a)).const_add a).prodMk (hasDerivAt_const t 1)
    have h_diff : DifferentiableAt ℂ (l.splittingIntegral g) (a + t • (b - a), 1) :=
      (analyticAt_splittingIntegral (by rwa [one_mul])).differentiableAt
    exact ((h_diff.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h_line).congr_deriv
      (fderiv_splittingIntegral_eq_zero hl h_mem h_acc (sub_mem hb ha))
  have h_const : l.splittingIntegral g (b, 1) = l.splittingIntegral g (a, 1) := by
    simpa using constant_of_has_deriv_right_zero (HasDerivAt.continuousOn h_deriv)
      (fun t ht ↦ (h_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (by simp)
  simp [flenstedJensen_eq_splittingIntegral, ha_acc, hb_acc, h_const]

/-- Let `l = 2λ` be a parameter of some gap `m` (distinct entries of one parity, those of `λ` at
opposite signs at least `m` apart) and `g` in `U(diag ε)`. Then c_λ(g) = `l.dsCoeff g` is
Flensted-Jensen's integral at `(a, a⁻¹ g)` for any block diagonal `a` such that `a⁻¹ g` is
accretive (positive definite Hermitian part). -/
theorem dsCoeff_eq_flenstedJensen {l : HCParam ε} {m : ℕ} (hl : l.HasGap m) {g : USign ε}
    {a : Matrix n n ℂ} (ha : a ∈ blockDiagAlg ε) (ha_acc : (a⁻¹ * g).IsAccretive) :
    l.dsCoeff g = l.flenstedJensen a (a⁻¹ * g) :=
  flenstedJensen_eq_of_accretive hl ha ha_acc (blockDiagPart_mem _) (by simp)

/-- Let `l = 2λ` be a parameter of gap `h` and `g = p z qᴴ` with `p`, `q` block diagonal and `z`
accretive (`z + zᴴ > 0`). For block diagonal `a` with `a⁻¹ g` accretive, Flensted-Jensen's integral
at `(a, a⁻¹ g)` is `∫_K m_Λ(p k) conj m_Λ(q k) / m_{-λ-ρ}(kᴴ z k) dk / ∫_K |m_Λ|²`, with the
products of minors `m_w = weightMinors w`, `Λ = l.lowestKType` and `λ + ρ = paramAddRho l`. For
invertible `p`, `q` one such `a` is `p q⁻¹`, so the integral depends only on the product
`p z qᴴ`. -/
theorem flenstedJensen_eq_integral_of_eq_mul_mul_conjTranspose {h : ℕ} (hl : l.HasGap h)
    {g a p q z : Matrix n n ℂ} (ha : a ∈ blockDiagAlg ε) (ha_acc : (a⁻¹ * g).IsAccretive)
    (hp : p ∈ blockDiagAlg ε) (hq : q ∈ blockDiagAlg ε) (hz : z.IsAccretive)
    (h_split : g = p * z * qᴴ) :
    l.flenstedJensen a (a⁻¹ * g) =
      (∫ k : maxCompactU ε, weightMinors l.lowestKType (p * k) *
          conj (weightMinors l.lowestKType (q * k)) /
          weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * z * k) ∂haarK ε) /
        l.lowestKType.kTypeNormSq := by
  -- The integral is `I(p, qᴴ)`, `I = l.splittingIntegral g`. By invariance it is `I(p q⁻¹, 1)`,
  -- the value at the splitting `g = (p q⁻¹) (q z qᴴ)`, which does not depend on the left factor.
  obtain ⟨hp_det, hq_det⟩ : p.det ≠ 0 ∧ q.det ≠ 0 := by
    simpa [h_split, hz.det_ne_zero] using ha_acc.det_ne_zero_and_inv_mul.1
  have h_left : (p * q⁻¹)⁻¹ * g = q * z * qᴴ := by
    simp [h_split, Matrix.mul_inv_rev, mul_assoc, hp_det, hq_det]
  have h_acc : ((p * q⁻¹)⁻¹ * g).IsAccretive := by
    simpa [h_left] using hz.conjTranspose_mul_mul (show qᴴ.det ≠ 0 by simp [hq_det])
  have h_invariance : l.splittingIntegral g (p * q⁻¹, 1) = l.splittingIntegral g (p, qᴴ) := by
    have h_shift :
        l.splittingIntegral g (p * q⁻¹ * q, qᴴ * 1) = l.splittingIntegral g (p * q⁻¹, 1) :=
      splittingIntegral_mul_conjTranspose_mul hl (by simpa using h_acc.det_ne_zero_and_inv_mul.2) hq
        hq_det
    rw [← h_shift, nonsing_inv_mul_cancel_right q p hq_det.isUnit, mul_one]
  have h_value : l.flenstedJensen a (a⁻¹ * g) =
      l.splittingIntegral g (p, qᴴ) / l.lowestKType.kTypeNormSq := by
    rw [flenstedJensen_eq_of_accretive hl (mul_mem hp (blockDiagAlg.inv_mem hq)) h_acc ha ha_acc,
      flenstedJensen_eq_splittingIntegral h_acc, h_invariance]
  -- It remains to compare the denominators of the two integrands.
  have h_middle : qᴴ * g⁻¹ * p = z⁻¹ := by
    simp [h_split, Matrix.mul_inv_rev, mul_assoc, hp_det, hq_det]
  have h_denom (k : maxCompactU ε) :
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * z * k) =
        weightMinors (paramAddRho l) ((k : Matrix n n ℂ)ᴴ * z⁻¹ * k) := by
    have h_inv : ((k : Matrix n n ℂ)ᴴ * z * k)⁻¹ = (k : Matrix n n ℂ)ᴴ * z⁻¹ * k := by
      simp [← maxCompactU.coe_inv, Matrix.mul_inv_rev, mul_assoc]
    rw [weightMinors_neg (hz.conjTranspose_mul_mul (GeneralLinearGroup.det_ne_zero _)).det_ne_zero,
      h_inv]
  simp only [h_value, HCParam.splittingIntegral, HCParam.splittingIntegrand, h_middle, h_denom,
    conj_weightMinors, conjTranspose_mul]

/-! ### The coefficient as a holomorphic function on the set of products -/

variable (ε) in
/-- The set of the matrices `g` for which `z = a⁻¹ g` is accretive (`z + zᴴ > 0`) for some `a` that
is block diagonal for the signs `ε`; such an `a` is invertible. These are the products `p z qᴴ` with
`p`, `q` invertible and block diagonal and `z` accretive; see `New.mem_splittable_iff`. -/
def splittable : Set (Matrix n n ℂ) :=
  {g : Matrix n n ℂ | ∃ a ∈ blockDiagAlg ε, (a⁻¹ * g).IsAccretive}

/-- A matrix lies in `New.splittable ε` if and only if it is a product `p z qᴴ` with `p`, `q`
invertible and block diagonal for the signs `ε` and `z` accretive. -/
theorem mem_splittable_iff {g : Matrix n n ℂ} :
    g ∈ splittable ε ↔ ∃ p ∈ blockDiagAlg ε, ∃ q ∈ blockDiagAlg ε, ∃ z : Matrix n n ℂ,
      p.det ≠ 0 ∧ q.det ≠ 0 ∧ z.IsAccretive ∧ g = p * z * qᴴ := by
  constructor
  · rintro ⟨a, ha, ha_acc⟩
    obtain ⟨ha_det, -⟩ : a.det ≠ 0 ∧ g.det ≠ 0 := by simpa using ha_acc.det_ne_zero
    exact ⟨a, ha, 1, one_mem _, a⁻¹ * g, ha_det, by simp, ha_acc, by simp [ha_det]⟩
  · rintro ⟨p, hp, q, hq, z, hp_det, hq_det, hz, rfl⟩
    have h_left : (p * q⁻¹)⁻¹ * (p * z * qᴴ) = qᴴᴴ * z * qᴴ := by
      simp [Matrix.mul_inv_rev, mul_assoc, hp_det, hq_det]
    refine ⟨p * q⁻¹, mul_mem hp (blockDiagAlg.inv_mem hq), ?_⟩
    rw [h_left]
    exact hz.conjTranspose_mul_mul (by simp [hq_det])

open scoped _root_.Classical in
/-- The coefficient on the set `New.splittable ε` of products: Flensted-Jensen's integral at
`(a, a⁻¹ g)` for a chosen block diagonal `a` with `a⁻¹ g` accretive, and `0` off this set. -/
noncomputable def HCParam.splitCoeff (l : HCParam ε) (g : Matrix n n ℂ) : ℂ :=
  if h_mem : g ∈ splittable ε then l.flenstedJensen h_mem.choose (h_mem.choose⁻¹ * g) else 0

/-- For a parameter `l` of gap `h`, the coefficient `l.splitCoeff g` is Flensted-Jensen's integral
at `(a, a⁻¹ g)` for every block diagonal `a` with `a⁻¹ g` accretive. -/
theorem splitCoeff_eq_flenstedJensen {h : ℕ} (hl : l.HasGap h) {g a : Matrix n n ℂ}
    (ha : a ∈ blockDiagAlg ε) (ha_acc : (a⁻¹ * g).IsAccretive) :
    l.splitCoeff g = l.flenstedJensen a (a⁻¹ * g) := by
  have h_mem : g ∈ splittable ε := ⟨a, ha, ha_acc⟩
  rw [HCParam.splitCoeff, dite_eq_left h_mem]
  obtain ⟨hb, hb_acc⟩ := h_mem.choose_spec
  exact flenstedJensen_eq_of_accretive hl ha ha_acc hb hb_acc

/-- The coefficient at a product. Let `l = 2λ` be a parameter of gap `h`: its entries are distinct
and congruent to `card n - 1` mod 2, and `|λ i - λ j| ≥ h` whenever `ε i ≠ ε j`. Let `p`, `q` be
invertible and block diagonal (commuting with `diag ε`) and `z` accretive (`z + zᴴ > 0`). Consider
`l.splitCoeff`, which at a matrix `g` with `a⁻¹ g` accretive for some block diagonal `a` is
Flensted-Jensen's integral at `(a, a⁻¹ g)` for a chosen such `a`, and is `0` elsewhere. Then
`l.splitCoeff (p z qᴴ)` is `∫_K m_Λ(p k) conj m_Λ(q k) / m_{-λ-ρ}(kᴴ z k) dk / ∫_K |m_Λ|²`; here
`K = U(diag ε) ∩ U(n)` carries its Haar measure of mass one, `m_w = weightMinors w` is the product
of principal minors of weight `w`, `Λ = l.lowestKType` and `λ + ρ = paramAddRho l`. -/
theorem splitCoeff_mul_mul_conjTranspose {h : ℕ} (hl : l.HasGap h) {p q z : Matrix n n ℂ}
    (hp : p ∈ blockDiagAlg ε) (hq : q ∈ blockDiagAlg ε) (hp_det : p.det ≠ 0) (hq_det : q.det ≠ 0)
    (hz : z.IsAccretive) :
    l.splitCoeff (p * z * qᴴ) =
      (∫ k : maxCompactU ε, weightMinors l.lowestKType (p * k) *
          conj (weightMinors l.lowestKType (q * k)) /
          weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * z * k) ∂haarK ε) /
        l.lowestKType.kTypeNormSq := by
  obtain ⟨a, ha, ha_acc⟩ := mem_splittable_iff.2 ⟨p, hp, q, hq, z, hp_det, hq_det, hz, rfl⟩
  rw [splitCoeff_eq_flenstedJensen hl ha ha_acc]
  exact flenstedJensen_eq_integral_of_eq_mul_mul_conjTranspose hl ha ha_acc hp hq hz rfl

/-- Let `l = 2λ` be a parameter of gap `h`: its entries are distinct and congruent to `card n - 1`
mod 2, and `|λ i - λ j| ≥ h` whenever `ε i ≠ ε j`. Then for every `g` in `U(diag ε)`,
`l.splitCoeff g = l.dsCoeff g`. Here `splitCoeff` is Flensted-Jensen's integral at `(a, a⁻¹ g)` for
a block diagonal `a` with `a⁻¹ g` accretive (and `0` if there is none), and `dsCoeff` is
`c_λ(g) = Ξ(a, a⁻¹ g)` with `a` the block diagonal part of `g`. -/
theorem splitCoeff_eq_dsCoeff {h : ℕ} (hl : l.HasGap h) (g : USign ε) :
    l.splitCoeff g = l.dsCoeff g :=
  splitCoeff_eq_flenstedJensen hl (blockDiagPart_mem _) (isAccretive_blockDiagPart_inv_mul g).2

/-- The coefficient in any splitting. Let `l = 2λ` be a parameter of gap `m`: its entries are
distinct and congruent to `card n - 1` mod 2, and `|λ i - λ j| ≥ m` whenever `ε i ≠ ε j`. Let `g` in
`U(diag ε)` be a product `p z qᴴ` with `p`, `q` block diagonal (commuting with `diag ε`) and `z`
accretive (`z + zᴴ > 0`). Then `l.dsCoeff g`, the function `c_λ(g) = Ξ(a, a⁻¹g)` with `a` the block
diagonal part of `g` and `Ξ` Flensted-Jensen's normalised integral, is `∫_K m_Λ(p k) conj m_Λ(q
k) / m_{-λ-ρ}(kᴴ z k) dk / ∫_K |m_Λ|²`; here `K = U(diag ε) ∩ U(n)` carries its Haar measure of mass
one, `m_w = weightMinors w` is the product of principal minors of weight `w`, `Λ = l.lowestKType`
and `λ + ρ = paramAddRho l`. -/
theorem dsCoeff_eq_integral_of_eq_mul_mul_conjTranspose {m : ℕ} (hl : l.HasGap m) {g : USign ε}
    {p q z : Matrix n n ℂ} (hp : p ∈ blockDiagAlg ε) (hq : q ∈ blockDiagAlg ε)
    (hz : z.IsAccretive) (h_split : (g : Matrix n n ℂ) = p * z * qᴴ) :
    l.dsCoeff g =
      (∫ k : maxCompactU ε, weightMinors l.lowestKType (p * k) *
          conj (weightMinors l.lowestKType (q * k)) /
          weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * z * k) ∂haarK ε) /
        l.lowestKType.kTypeNormSq := by
  obtain ⟨hp_det, hq_det⟩ : p.det ≠ 0 ∧ q.det ≠ 0 := by
    simpa [h_split, hz.det_ne_zero] using GeneralLinearGroup.det_ne_zero (g : GL n ℂ)
  rw [← splitCoeff_eq_dsCoeff hl, h_split]
  exact splitCoeff_mul_mul_conjTranspose hl hp hq hp_det hq_det hz

end New

/-! ## Triangular factors -/

/-! ## c_λ as a smooth function on U(diag ε) -/

section PsiSmooth

open _root_.GRHReadable.Set _root_.Set _root_.Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (l : New.HCParam (n := n) ε)

/-- The function c_λ, l = 2λ, regarded as an element of the space of smooth complex functions on
U(diag ε). -/
@[simps]
noncomputable def New.HCParam.dsCoeffSmooth : SmoothU ε ℂ :=
  ⟨(l.dsCoeff ·),
    -- Multiply `dsCoeff` by a smooth cutoff that is `1` on the closed image of the group and is
    -- supported where `dsCoeff` is analytic.
    have ⟨f, hf⟩ : ∃ f : SmoothPartitionOfUnity Unit (modelWithCornersSelf ℝ (Matrix n n ℂ))
          (Matrix n n ℂ) (range fun x : U (signMatrix ε) ↦ x),
        f.IsSubordinate fun _ : Unit ↦ {x : Matrix n n ℂ | AnalyticAt ℂ l.dsCoeff x} :=
      SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ (Matrix n n ℂ))
        isClosedEmbedding_U.isClosed_range _ (fun _ ↦ isOpen_analyticAt ℂ l.dsCoeff)
        (subset_iUnion_of_subset () (range_subset_iff.mpr analyticAt_dsCoeff))
    ⟨⟨_, (f.contMDiff_finsum_smul fun i _ hx ↦
        (hf i hx).restrictScalars.contDiffAt.contMDiffAt).contDiff⟩,
      funext (by simp [↓← finsum_smul, f.sum_eq_one])⟩⟩

/-- The function c_λ = `HCParam.dsCoeff l` is continuous on U(diag ε): its composite with any
continuous map `f : X → U(diag ε)` is continuous. Here c_λ(g) = Ξ(a, a⁻¹g), with `a` the block
diagonal part of `g` and Ξ Flensted-Jensen's normalised integral. -/
@[fun_prop]
lemma New.continuous_dsCoeff {X : Type*} [TopologicalSpace X] {f : X → USign ε}
    (hf : Continuous f) : Continuous (fun x : X ↦ l.dsCoeff (f x)) :=
  (SmoothU.continuous l.dsCoeffSmooth).comp hf

end PsiSmooth

/-! ## The Casimir eigenvalue of c_λ -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.U end GRHReadable.New.U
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

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.ComplexOrder _root_.GRHReadable.New.U


variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε} {h : ℕ}

/-- For g in U(diag ε) and a weight w, the product of principal minors m_w = `New.weightMinors` w
takes conjugate values at g and at g⁻¹. -/
theorem weightMinors_unitary_inv (g : USign ε) (w : n → ℤ) :
    weightMinors w (g : Matrix n n ℂ)⁻¹ = conj (weightMinors w g) := by
  -- Each principal minor of `g⁻¹` is the conjugate of that of `g` (`principalMinor_coe_inv`).
  have h_minor (p : n → Prop) [DecidablePred p] :
      principalMinor (g : Matrix n n ℂ)⁻¹ p = conj (principalMinor (g : Matrix n n ℂ) p) := by
    simpa using U.principalMinor_coe_inv (p := p) g
  have h_det : (g : Matrix n n ℂ)⁻¹.det = conj (g : Matrix n n ℂ).det := by
    simpa [principalMinor_of_forall] using h_minor ⊤
  rw [conj_weightMinors]
  simp [weightMinors, h_minor, h_det]

/-- For g in U(diag ε) and a weight w, negating w conjugates the product of minors m_w(g). -/
theorem weightMinors_unitary_neg (g : USign ε) (w : n → ℤ) :
    weightMinors (-w) g = conj (weightMinors w g) := by
  rw [weightMinors_neg, weightMinors_unitary_inv]; simp [GeneralLinearGroup.det_ne_zero]

/-- The group U(J) of a matrix J is σ-compact. -/
instance instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU {J : Matrix n n ℂ} : SigmaCompactSpace (U J) := inferInstance

/-- The function c_λ = `l.dsCoeff` takes the value 1 at the identity. -/
@[simp]
theorem dsCoeff_one : l.dsCoeff 1 = 1 := by
  -- At the identity the integrand of `flenstedJensen` is `|m_Λ(k)|²`, with integral `kTypeNormSq`.
  have h_norm : ∫ k : maxCompactU ε, weightMinors l.lowestKType k *
      conj (weightMinors l.lowestKType k) ∂haarK ε = (l.lowestKType.kTypeNormSq : ℂ) := by
    simp [RCLike.mul_conj, kTypeNormSq, ← integral_complex_ofReal]
  simp [dsCoeff, flenstedJensen, ← maxCompactU.coe_inv, h_norm, ne_of_gt]

/-- For a parameter l = 2λ of gap h (`l.HasGap h`), p, q in K = U(diag ε)∩U(n) and z in U(diag ε)
positive definite, c_λ(pzq⁻¹) equals ∫_K m_Λ(pu) conj(m_Λ(qu)) / m_{−λ−ρ}(uᴴzu) du divided by ∫_K
|m_Λ|², where du is the Haar measure of mass one. Here c_λ = `l.dsCoeff` is the function g ↦ Ξ(a,
a⁻¹g), with a the block diagonal part of g and Ξ the normalised integral
`New.HCParam.flenstedJensen`. The function m_w(g) = `New.weightMinors w` is the product over all
integers t of the principal minor of g on {i | t ≤ w i}, each factor with t ≤ 0 divided by det g,
and Λ = `l.lowestKType` and λ + ρ = `paramAddRho l`. -/
theorem dsCoeff_polar (hg : l.HasGap h) (p q : maxCompactU ε) {z : USign ε}
    (hz : (z : Matrix n n ℂ).PosDef) :
    l.dsCoeff ((p * z * q⁻¹ : USign ε) : Matrix n n ℂ) =
      (∫ u : maxCompactU ε, weightMinors l.lowestKType (p * u.val) *
          conj (weightMinors l.lowestKType (q * u)) /
          weightMinors (-paramAddRho l) ((u : Matrix n n ℂ)ᴴ * z * u) ∂haarK ε) /
        l.lowestKType.kTypeNormSq :=
  dsCoeff_eq_integral_of_eq_mul_mul_conjTranspose hg (mem_maxCompactU.1 p.property)
    (mem_maxCompactU.1 q.property) hz.isAccretive (by simp [← maxCompactU.coe_inv])

/-- For a parameter λ of gap h and g in U(diag ε), c_λ(g⁻¹) is the complex conjugate of c_λ(g). -/
theorem dsCoeff_inv (hg : l.HasGap h) (g : USign ε) : l.dsCoeff ↑g⁻¹ = conj (l.dsCoeff g) := by
  -- Write `g = k z` with `z > 0`. Then `g⁻¹ = z⁻¹ k⁻¹`, and the integrands of `dsCoeff_polar` for
  -- the two are conjugate, because `weightMinors` is conjugated by inversion.
  obtain ⟨k, z, hz, rfl, -⟩ := exists_polar g
  let F (u : maxCompactU ε) : ℂ := weightMinors l.lowestKType (k * u.val) *
    conj (weightMinors l.lowestKType u) /
    weightMinors (-paramAddRho l) ((u : Matrix n n ℂ)ᴴ * z * u)
  have h_denom (u : maxCompactU ε) (w : n → ℤ) :
      weightMinors w ((u : Matrix n n ℂ)⁻¹ * ((z : Matrix n n ℂ)⁻¹ * u)) =
        conj (weightMinors w ((u : Matrix n n ℂ)⁻¹ * (z * u))) := by
    simpa [mul_assoc, Matrix.mul_inv_rev, GeneralLinearGroup.det_ne_zero] using
      weightMinors_unitary_inv ((u : USign ε)⁻¹ * z * (u : USign ε)) w
  have h_self : l.dsCoeff ↑(k * z) = (∫ u, F u ∂haarK ε) / l.lowestKType.kTypeNormSq := by
    simpa [F] using dsCoeff_polar hg k 1 hz
  have h_inv : l.dsCoeff ↑(k * z)⁻¹ = (∫ u, conj (F u) ∂haarK ε) / l.lowestKType.kTypeNormSq := by
    simpa [F, mul_assoc, mul_comm, ← maxCompactU.coe_inv, Matrix.mul_inv_rev, h_denom] using
      dsCoeff_polar hg 1 k (z := z⁻¹) (by simpa using hz)
  rw [h_inv, h_self, integral_conj, map_div₀, Complex.conj_ofReal]

/-- Let `l = 2λ` be a parameter of gap `h`: its entries are distinct and congruent to `card n - 1`
mod 2, and `|λ i - λ j| ≥ h` whenever `ε i ≠ ε j`. Let c_λ = `l.dsCoeff` be the function
c_λ(g) = Ξ(a, a⁻¹g), where a is the block diagonal part of g and Ξ is the normalised integral
`New.HCParam.flenstedJensen`. Then for every g in U(diag ε), c_{−λ}(g) is the complex conjugate of
c_λ(g). -/
@[simp]
theorem dsCoeff_neg (hg : l.HasGap h) (g : USign ε) : (-l).dsCoeff g = conj (l.dsCoeff g) := by
  -- `lowestKType` and `paramAddRho` change sign with `l`, and this conjugates the integrand of
  -- `dsCoeff_polar`.
  have h_mu : paramAddRho (-l) = -paramAddRho l := by
    grind [two_mul_paramAddRho, hg.neg, twoRho_neg, Pi.neg_def]
  obtain ⟨k, z, hz, rfl, -⟩ := exists_polar g
  let F (u : maxCompactU ε) : ℂ := weightMinors l.lowestKType (k * u.val) *
    conj (weightMinors l.lowestKType u) /
    weightMinors (-paramAddRho l) ((u : Matrix n n ℂ)ᴴ * z * u)
  have h_pos : l.dsCoeff ↑(k * z) = (∫ u, F u ∂haarK ε) / l.lowestKType.kTypeNormSq := by
    simpa [F] using dsCoeff_polar hg k 1 hz
  have h_conj (u : maxCompactU ε) :
      weightMinors (paramAddRho l) ((u : Matrix n n ℂ)⁻¹ * z * u) =
        conj (weightMinors (-paramAddRho l) ((u : Matrix n n ℂ)⁻¹ * z * u)) := by
    simpa using weightMinors_unitary_neg (u⁻¹ * z * u : USign ε) (-paramAddRho l)
  have h_num (u : maxCompactU ε) : weightMinors (-l.lowestKType) (k * u.val) =
      conj (weightMinors l.lowestKType (k * u.val)) := by
    simpa using weightMinors_unitary_neg (k * u : USign ε) l.lowestKType
  have h_neg : (-l).dsCoeff ↑(k * z) = (∫ u, conj (F u) ∂haarK ε) / l.lowestKType.kTypeNormSq := by
    simpa [F, h_mu, h_num, h_conj, ← maxCompactU.coe_inv, kTypeNormSq,
      weightMinors_unitary_neg] using dsCoeff_polar hg.neg k 1 hz
  rw [h_neg, h_pos, integral_conj, map_div₀, Complex.conj_ofReal]

end New

/-!
## The lowest K-type of c_λ and vanishing outside Λ + cone

The projection formula for c_λ(x k b) is proved for b near 1, by writing c_λ as Flensted-Jensen's
integral and averaging over a circle in K, and is continued analytically to every b in U(diag ε).
-/

section KTypeProjection

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.GRHReadable.New _root_.GRHReadable.New.DiscreteSeries

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {h : ℕ}

/-- If `β` is `0` or lies outside `l.rootCone`, there is an order `o` opposite to `l` for which
`o ⬝ᵥ β` is a natural number that vanishes only for `β = 0`. -/
theorem New.exists_order_dotProduct_eq_natCast {β : n → ℤ} (h_cone : β ≠ 0 → β ∉ l.rootCone) :
    ∃ (o : n → ℤ) (N : ℕ),
      (∀ i j : n, l j < l i → o i < o j) ∧ (N : ℤ) = o ⬝ᵥ β ∧ (N = 0 ↔ β = 0) := by
  by_cases hβ : β = 0
  · exact ⟨-l, 0, by simp [hβ]⟩
  · obtain ⟨o, ho, h_not_le⟩ := not_forall₂.1 (h_cone hβ)
    have h_pos : 0 < o ⬝ᵥ β := not_le.1 h_not_le
    exact ⟨o, (o ⬝ᵥ β).toNat, ho, Int.toNat_of_nonneg h_pos.le, by simp [hβ, h_pos]⟩

variable [DecidableEq n]

/-- The integral ∫_K conj(m_ν(k)) c_λ(x k z) dk, with m_ν = `weightMinors ν` and
c_λ = `l.dsCoeff`, is analytic in the matrix `z` at every point of U(diag ε). -/
theorem New.analyticAt_integral_conj_weightMinors_mul_dsCoeff (ν : n → ℤ) (x b : USign ε) :
    AnalyticAt ℂ
      (fun z : Matrix n n ℂ ↦ ∫ k : maxCompactU ε,
        conj (weightMinors ν k) * l.dsCoeff (x * k * z) ∂haarK ε) b := by
  -- The integrand is an analytic family in `z`, with parameter `(conj (m_ν k), x k)` continuous on
  -- the compact group `K`.
  let param (k : maxCompactU ε) : ℂ × Matrix n n ℂ :=
    (conj (weightMinors ν k), (x * k : Matrix n n ℂ))
  have h_param : Continuous param := by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])
  exact (IsAnalyticFamily.of_analyticAt (ι := param) (p := (b : Matrix n n ℂ)) h_param
    (fun (z, y, g) ↦ y * l.dsCoeff (g * z)) fun (k : maxCompactU ε) ↦ by
      have h_coeff := l.analyticAt_dsCoeff (x * k * b)
      fun_prop).analyticAt_integral (haarK ε)

end KTypeProjection
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Matrix.PosDef end GRHReadable.Matrix.PosDef
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
namespace GRHReadable.New.U end GRHReadable.New.U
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

namespace New

/-!
## The determinant of the block diagonal part a_g

* `New.norm_det_blockDiagPart`: `|det a_g|` is the square of the absolute value of the minor on the
  indices of either sign; so the principal minor of g ∈ U(diag ε) on {i | ε i = σ}, for either sign
  σ, is nonzero (`New.U.principalMinor_sign_ne_zero`).
-/

section BlockDiagonalDet

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.MatrixOrder _root_.CStarAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.Unitary _root_.Complex _root_.GRHReadable.New.U _root_.CStarRing

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- For `g` in `U(diag ε)` and either sign `σ`, the determinant of the block diagonal part of `g`
(its entries `g i j` with `ε i = ε j`, zero elsewhere) has absolute value the square of that of the
principal minor of `g` on `{i | ε i = σ}` (the determinant of the submatrix on these indices). -/
theorem norm_det_blockDiagPart (σ : ℤˣ) (g : USign ε) :
    ‖(blockDiagPart ε g).det‖ = ‖principalMinor g (ε · = σ)‖ ^ 2 := by
  -- `blockDiagPart ε g` is block diagonal with the two principal blocks of `g`, whose minors have
  -- equal norm.
  have h_zero : ∀ i : n, ¬ε i = σ → ∀ j : n, ε j = σ → blockDiagPart ε g i j = 0 := by
    aesop (add simp blockDiagPart)
  -- there are only two signs, so `ε` is constant on the complement of `{i | ε i = σ}` as well
  have h_block (p : n → Prop) (hp : ∀ i j : n, p i → p j → ε i = ε j) :
      (blockDiagPart ε g).toSquareBlockProp p = g.val.val.toSquareBlockProp p :=
    ext fun i j ↦ ite_eq_left (hp i j i.prop j.prop)
  calc
    _ = ‖principalMinor g (ε · = σ)‖ * ‖principalMinor g (¬ε · = σ)‖ := by
      simp [twoBlockTriangular_det _ _ h_zero, principalMinor, h_block (ε · = σ) (by grind),
        h_block (¬ε · = σ) (by simp +contextual [Int.units_ne_iff_eq_neg])]
    _ = ‖principalMinor g (ε · = σ)‖ ^ 2 := by simp [principalMinor_compl, sq]

@[simp]
theorem U.principalMinor_sign_ne_zero (σ : ℤˣ) (g : USign ε) : principalMinor g (ε · = σ) ≠ 0 := by
  -- if the minor vanished, so would the determinant of the invertible matrix `blockDiagPart ε g`
  intro h_zero
  simpa [h_zero] using norm_det_blockDiagPart σ g

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For `g` in `U(diag ε)`, the determinant of the block diagonal part of `g` has absolute value at
least `(‖g‖ / 2)²`, where `‖g‖` is the L² operator norm. -/
theorem sq_le_norm_det_blockDiagPart (g : USign ε) [Nonempty n] :
    (‖g.val.val‖ / 2) ^ 2 ≤ ‖(blockDiagPart ε g).det‖ := by
  -- Write `g = k * z` with `k` in `maxCompactU ε` and `z` positive definite. The block diagonal
  -- part of `z` is `(z + z⁻¹) / 2`, so its determinant is the product of `(x + x⁻¹) / 2` over the
  -- eigenvalues `x` of `z`. Each factor is at least 1, and `‖z‖`, `‖z‖⁻¹` are eigenvalues.
  obtain ⟨k, z, hz, rfl, -⟩ := exists_polar g
  have hz_herm : z.val.val.IsHermitian := hz.1
  let ev : n → ℝ := hz_herm.eigenvalues
  have h_block : blockDiagPart ε z = hz_herm.cfc fun x : ℝ ↦ 2⁻¹ * (x + x⁻¹) := by
    rw [← hz_herm.cfc_eq, cfc_const_mul .., cfc_add .., cfc_id' .., cfc_inv_id _]
    -- with `J = signMatrix ε`: the left side is `(z + J z J) / 2`, and `z⁻¹ = J zᴴ J = J z J`
    simp [blockDiagPart_eq, inv_coe_eq_mul_conjTranspose_mul, hz_herm.eq, ← ext_iff]
  -- the unitary factor `k` changes neither side
  have h_norm : ‖(k * z : USign ε).val.val‖ = ‖z.val.val‖ := by
    simp [norm_mem_unitary_mul, mem_iff, ← maxCompactU.coe_inv, star]
  have h_det : ‖(blockDiagPart ε (k * z : USign ε)).det‖ = ∏ x : n, 2⁻¹ * |ev x + (ev x)⁻¹| := by
    -- the excluded simp lemmas would rewrite the conjugation and casts before `det` is evaluated
    simp [← mem_maxCompactU, h_block, IsHermitian.cfc, -conjStarAlgAut_apply, -ofReal_mul, ev]
  have h_spec : spectrum ℝ z.val.val = Set.range ev := hz_herm.spectrum_real_eq_range_eigenvalues
  obtain ⟨i, hi⟩ : ‖z.val.val‖ ∈ Set.range ev := h_spec.le norm_mem_spectrum_of_nonneg
  -- `‖z⁻¹‖ = ‖z‖` lies in the spectrum of `z⁻¹`
  obtain ⟨j, hj⟩ : ‖z.val.val‖⁻¹ ∈ Set.range ev := by
    rw [← h_spec, ← norm_inv z]
    exact spectrum.inv₀_mem (norm_mem_spectrum_of_nonneg (CFC.inv_nonneg_of_nonneg _))
  have h_factor (x : n) : 1 ≤ 2⁻¹ * |ev x + (ev x)⁻¹| := by
    grind [one_le_cosh (log (ev x)), cosh_log (hz.eigenvalues_pos x)]
  rw [h_norm, h_det]
  calc
    (‖z.val.val‖ / 2) ^ 2 ≤ ((‖z.val.val‖ + ‖z.val.val‖⁻¹) / 2) ^ 2 := by bound
    _ = ∏ x ∈ {i, j}, 2⁻¹ * |ev x + (ev x)⁻¹| := by
      -- if `i = j`, then `‖z‖ = ‖z‖⁻¹` and both sides are `1`
      rcases eq_or_ne i j with rfl | h_ne <;> grind [Finset.prod_pair]
    _ ≤ ∏ x, 2⁻¹ * |ev x + (ev x)⁻¹| :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
        (fun x _ ↦ zero_le_one.trans (h_factor x)) fun x _ _ ↦ h_factor x

end BlockDiagonalDet

/-!
## Decay bounds for c_λ

* `New.norm_dsCoeff_sq_mul_det_pow_le_one`: if `l` has gap `h` (`New.HCParam.HasGap`), then
  |c_λ(g)|² · |det a_g|^c ≤ 1 for natural numbers c ≤ h.
-/

section PsiDecay

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Matrix.PosDef _root_.Matrix.PosDef _root_.GRHReadable.New.U

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε}

/-- Let `g` in U(diag ε) be positive definite with positive definite block diagonal part `a`, and
let `μ ≤ v` be integer vectors such that, for an integer `t`, the indices `i` with `μ i < t ≤ v i`
all have the same sign. Then |Δ_{t≤v}(a)| ≤ |Δ_{t≤μ}(a)| · |Δ_{t≤μ}(g)| · |Δ_{v<t}(g)|, where Δ is
the principal minor on the indicated indices. -/
theorem norm_principalMinor_blockDiagPart_le {μ v : n → ℤ} (h_le : ∀ i : n, μ i ≤ v i) (t : ℤ)
    (h_sign : ∀ i j : n, μ i < t → t ≤ v i → μ j < t → t ≤ v j → ε i = ε j) {g : USign ε}
    (hg_pos : g.val.val.PosDef) (ha_pos : (blockDiagPart ε g).PosDef) :
    ‖principalMinor (blockDiagPart ε g) (t ≤ v ·)‖ ≤
      ‖principalMinor (blockDiagPart ε g) (t ≤ μ ·)‖ *
        (‖principalMinor g (t ≤ μ ·)‖ * ‖principalMinor g (v · < t)‖) := by
  -- Off `p` all signs agree, so there the block diagonal part coincides with `g`.
  let p (i : n) : Prop := t ≤ μ i ∨ v i < t
  have h_block : principalMinor (blockDiagPart ε g) (¬p ·) = principalMinor g (¬p ·) :=
    congrArg Matrix.det (ext fun i j ↦ ite_eq_left (by grind))
  -- Fischer's inequality for `a`, the passage to the complement, Fischer's inequality for `g`.
  calc
    _ ≤ ‖principalMinor (blockDiagPart ε g) (t ≤ μ ·)‖ *
          ‖principalMinor (blockDiagPart ε g) (¬p ·)‖ :=
      fischer_inequality ha_pos.posSemidef _ _ (by grind) (by grind)
    _ = ‖principalMinor (blockDiagPart ε g) (t ≤ μ ·)‖ * ‖principalMinor g p‖ := by
      simp [h_block, principalMinor_compl]
    _ ≤ _ := by grw [fischer_inequality hg_pos.posSemidef _ _ (by grind) fun _ ↦ .rfl]

/-- Let `l = 2λ` be a parameter of gap h (entries distinct and congruent to `card n - 1` mod 2, with
|λ i - λ j| ≥ h whenever ε i ≠ ε j), let c ≤ h be a natural number, and let `g` be a positive
definite element of U(diag ε) with block diagonal part `a` (the entries (i, j) with ε i = ε j). Then
`|det a| ^ c ≤ |m_{-λ-ρ}(g)|²`. Here λ + ρ is `paramAddRho l`, with ρ the half sum of all roots
positive for l, and m_w = `weightMinors w` is the product over integers t of the principal minors of
g on {i | t ≤ w_i}, each factor with t ≤ 0 divided by det g. -/
theorem norm_det_blockDiagPart_pow_le {h : ℕ} (hg : l.HasGap h) {c : ℕ} (hc : c ≤ h) (g : USign ε)
    (hg_pos : g.val.val.PosDef) :
    ‖(blockDiagPart ε g).det‖ ^ c ≤ ‖weightMinors (-paramAddRho l) g‖ ^ 2 := by
  -- With `μ = λ + ρ` and `v = μ + c` one has `m_v = m_μ · det ^ c`. The claim then reads
  -- `|m_v(a)| ≤ |m_μ(a) m_μ(g) m_v(g⁻¹)|`, which is proved factor by factor.
  -- (The form `ite True c 0` is the one that `weightMinors_add_ite` rewrites.)
  let a : Matrix n n ℂ := blockDiagPart ε g
  let μ : n → ℤ := paramAddRho l
  let v (i : n) : ℤ := μ i + (if True then ↑c else 0)
  -- `a` is the mean of the positive definite matrices `g` and `g⁻¹`.
  have ha_pos : (blockDiagPart ε g).PosDef := by
    rw [← hg_pos.isHermitian]
    simp [blockDiagPart_eq, ← inv_coe_eq_mul_conjTranspose_mul, hg_pos, PosDef.add, PosDef.smul]
  suffices ‖weightMinors v a‖ ≤ ‖weightMinors μ a * weightMinors μ g * weightMinors v g⁻¹‖ by
    -- cancel `|m_μ(a)|`, using `m_v = m_μ · det ^ c` and `m_μ(g⁻¹) = m_{-μ}(g) = conj m_μ(g)`
    simpa [a, μ, v, principalMinor_of_forall, ↓weightMinors_add_ite, weightMinors_neg,
      weightMinors_unitary_inv, ha_pos.isAccretive, field, GeneralLinearGroup.det_ne_zero]
  -- Write each `weightMinors` as a product of minors over `-B < t ≤ B`; by
  -- `jacobi_complementary_minor` and `|det g| = 1`, a minor of `g⁻¹` has the norm of the
  -- complementary minor of `g`.
  obtain ⟨B, h_bounds⟩ : ∃ B : ℤ, ∀ i : n, (-B ≤ μ i ∧ μ i ≤ B) ∧ (-B ≤ v i ∧ v i ≤ B) := by
    simpa [abs_le] using Finite.exists_le (|μ| ⊔ |v|)
  have h_prod : (∏ t ∈ Ioc (-B) B, ‖principalMinor a (t ≤ v ·)‖) ≤
      ∏ t ∈ Ioc (-B) B, ‖principalMinor a (t ≤ μ ·)‖ *
        (‖principalMinor g (t ≤ μ ·)‖ * ‖principalMinor g (v · < t)‖) := by
    refine prod_le_prod₀ (fun t _ ↦ norm_nonneg _) fun t _ ↦
      norm_principalMinor_blockDiagPart_le (fun i ↦ by simp [v]) t ?_ hg_pos ha_pos
    -- Where `μ < t ≤ μ + c` all signs agree, by the gap.
    grind [paramAddRho, HasGap, hg.mono hc]
  -- both sides of the goal are now `(|det a| ^ B)⁻¹` times the two sides of `h_prod`
  simpa [a, h_bounds, jacobi_complementary_minor, weightMinors_eq_det_zpow_mul_prod _ (-B) B,
    mul_assoc, ← prod_mul_distrib, GeneralLinearGroup.det_ne_zero] using
    mul_le_mul_of_nonneg_left h_prod (show (0 : ℝ) ≤ (‖a.det‖ ^ B)⁻¹ by positivity)

/-- For a parameter l = 2λ of gap h (entries of λ with different signs are at least h apart), a
natural number c ≤ h, and g in U(diag ε): |c_λ(g)|²·|det a_g|^c ≤ 1, where c_λ = `l.dsCoeff` is the
discrete series coefficient and a_g is the block diagonal part of g. -/
theorem norm_dsCoeff_sq_mul_det_pow_le_one {h : ℕ} (hg : l.HasGap h) {c : ℕ} (hc : c ≤ h)
    (g : USign ε) : ‖l.dsCoeff g‖ ^ 2 * ‖(blockDiagPart ε g).det‖ ^ c ≤ 1 := by
  -- In `dsCoeff_polar`, bound the denominator below by `norm_det_blockDiagPart_pow_le` and the
  -- numerator by `2 |a b| ≤ |a|² + |b|²`; both squares integrate to `kTypeNormSq`.
  obtain ⟨k, z, hz, h_polar, -⟩ := exists_polar g
  set D : ℝ := ‖(blockDiagPart ε g).det‖ ^ c with hD
  have hD_pos : 0 < D := by simp [hD]
  let f (u : maxCompactU ε) : ℝ := ‖weightMinors l.lowestKType u.val‖ ^ 2
  have h_int : Integrable f (haarK ε) :=
    DiscreteSeries.integrable_of_compactSpace
      (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero]))
  -- Factors from `K` on either side do not change `|det a|`, `a` the block diagonal part; so
  -- `g = k * z` and `u⁻¹ * z * u` have the same `D`.
  have h_denom (u : maxCompactU ε) :
      √D ≤ ‖weightMinors (-paramAddRho l) (u.val.val.valᴴ * z * u)‖ := by
    have h_conj_pos : (u⁻¹ * z * u : USign ε).val.val.PosDef := by
      simp [maxCompactU.coe_inv, hz.conjTranspose_mul_mul_same, mulVec_injective_of_isUnit]
    simpa [← mem_maxCompactU, sqrt_le_iff, hD, h_polar, ← maxCompactU.coe_inv] using
      norm_det_blockDiagPart_pow_le hg hc (u⁻¹ * z * u) h_conj_pos
  let F (u : maxCompactU ε) : ℂ :=
    weightMinors l.lowestKType (k * u.val) * starRingEnd ℂ (weightMinors l.lowestKType u) /
      weightMinors (-paramAddRho l) (u.val.val.valᴴ * z * u)
  have h_point (u : maxCompactU ε) : ‖F u‖ ≤ (f (k * u) + f u) / 2 / √D := by
    grw [norm_div, norm_mul, RCLike.norm_conj, ← h_denom u, ← two_mul_le_add_sq]
    simp [mul_assoc]
  have h_psi : ‖l.dsCoeff g‖ ≤ 1 / √D := by
    have h_formula : l.dsCoeff g = (∫ u, F u ∂haarK ε) / l.lowestKType.kTypeNormSq := by
      simpa [F, ← h_polar] using dsCoeff_polar hg k 1 hz
    grw [h_formula, norm_div, norm_integral_le_of_norm_le _ (.of_forall h_point)]
    · -- the two squares have the same integral `kTypeNormSq`, by invariance of `haarK`
      simp only [integral_div, integral_add (h_int.comp_mul_left k) h_int, add_self_div_two,
        integral_mul_left_eq_self f k, f]
      simp [field, abs_of_pos (kTypeNormSq_pos ..), div_self_le_one]
    · exact (((h_int.comp_mul_left k).add h_int).div_const 2).div_const _
  grw [h_psi, div_pow, sq_sqrt hD_pos.le, one_pow, one_div_mul_cancel hD_pos.ne']

/-- For nonempty n, a parameter l = 2λ of gap h, a natural number c ≤ h and g in U(diag ε):
|c_λ(g)| ≤ (2/‖g‖)^c, with the operator norm. -/
theorem DiscreteSeries.norm_dsCoeff_le_pow {h : ℕ} (hg : l.HasGap h) {c : ℕ} (hc : c ≤ h)
    (g : USign ε) [Nonempty n] : ‖l.dsCoeff g‖ ≤ (2 / ‖g.val.val‖) ^ c := by
  -- Use `(‖g‖ / 2)² ≤ |det a|`, `a` the block diagonal part of `g`, in the previous bound.
  have h_sq : (‖l.dsCoeff g‖ * (‖g.val.val‖ / 2) ^ c) ^ 2 ≤ 1 := by
    grw [mul_pow, pow_right_comm, sq_le_norm_det_blockDiagPart,
      norm_dsCoeff_sq_mul_det_pow_le_one hg hc]
  rwa [← inv_div, inv_pow, ← one_div, le_div_iff₀ (by simp), ← sq_le_one_iff₀ (by positivity)]

end PsiDecay

end New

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

/-- The space U(𝔤)c_λ, l = 2λ, generated by c_λ under right derivatives inside the smooth
functions on U(diag ε). -/
abbrev HCParam.DsModule : Submodule ℂ (SmoothU ε ℂ) :=
  (rightDeriv ε ℂ).filtration 1 l.dsCoeffSmooth 0

/-- The function c_λ regarded as an element of the module U(𝔤)c_λ that it generates. -/
@[simps]
def HCParam.dsGenerator : l.DsModule := ⟨l.dsCoeffSmooth, self_mem_filtration⟩

/-! ### Smearing -/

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
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.SchwartzBruhat
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

attribute [local grind] IsSchwartzBruhat

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]
  (S : Set (FinPlace E)) (g : Gf E n) (hS : S.IsConjDisjoint) {Ψ : (n → 𝔸f E) → ℂ}
  [hΨ : IsSchwartzBruhat S Ψ]

/-! ### The Schrödinger model -/

variable {S}

variable [WeilData E]

section

omit [DecidableEq n]

include hS in
/-- The Heisenberg law, for `S` disjoint from its conjugate (hypothesis `hS`): the operators compose
up to the bicharacter `β` of `New.stdLattice.finHeisenberg` at the parts of `y` and `y'` at
`S ∪ S̄`. -/
lemma schrodingerAct_schrodingerAct (y y' : n → 𝔸f E) (f : (n → 𝔸f E) → ℂ) :
    schrodingerAct S y (schrodingerAct S y' f) =
      (stdLattice.finHeisenberg E n).β (idem S.conjClosure • y) (idem S.conjClosure • y') •
        schrodingerAct S (y + y') f := by
  funext x
  simp only [schrodingerAct_apply, Pi.smul_apply, smul_eq_mul]
  -- Both sides are `selfDualAddChar E` of an exponent times `f (x + y + y')`. With `e = idem S`,
  -- the exponents differ by `t + star t` for `t = -(half * e * y* y')`, on which
  -- `selfDualAddChar E` is `1`.
  set t : 𝔸f E := -(half * idem S * star y ⬝ᵥ y') with ht
  have h_exp :
      half * star y ⬝ᵥ idem S • (x + (x + y)) + half * star y' ⬝ᵥ idem S • (x + y + (x + y + y')) =
        half * star (idem S.conjClosure • y') ⬝ᵥ idem S.conjClosure • y +
            half * star (y + y') ⬝ᵥ idem S • (x + (x + (y + y'))) + (t + star t) + 0 := by
    have h_idem_star : star (idem S) * star (idem S) = star (idem S) := by
      rw [← star_mul, idem_mul_self]
    rw [ht, idem_conjClosure_eq_add_star hS]
    simp only [star_smul, star_add, star_neg, star_star, star_mul, star_half, smul_dotProduct,
      dotProduct_smul, add_dotProduct, dotProduct_add, add_smul, smul_add, smul_eq_mul]
    linear_combination
      -(half * (star y' ⬝ᵥ y)) * idem_mul_self S - (half * (star y' ⬝ᵥ y)) * h_idem_star -
        (2 * half * (star y' ⬝ᵥ y)) * idem_mul_star hS +
        (half * star (idem S)) * (Matrix.star_dotProduct y' y).symm
  have h_beta : (stdLattice.finHeisenberg E n).β (idem S.conjClosure • y) (idem S.conjClosure • y')
      = selfDualAddChar E (half * star (idem S.conjClosure • y') ⬝ᵥ idem S.conjClosure • y) := rfl
  rw [h_beta, ← mul_assoc, ← mul_assoc, ← map_add_eq_mul, ← map_add_eq_mul,
    selfDualAddChar_congr t (zero_mem _) h_exp, add_assoc x y y']

end

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.NamedData
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.IsSchwartzBruhat end GRHReadable.New.IsSchwartzBruhat
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

include hS

/-! ### Naming is well defined when `S` is disjoint from its conjugate -/

/-- Let S be disjoint from its conjugate, let c, c′ be finitely supported coefficients indexed by
finite adelic vectors y, and let f, f′ ∈ 𝒮(V). Set A_c = `V.heisenbergCombination S c`, the operator
∑ c_y ϱ(αy₊) P^S on 𝒮(V) with y₊ the part of y above S ∪ S̄, and Ψ_c = `schrodingerCombination S c`,
the function ∑ c_y (`New.schrodingerAct` S y applied to the indicator of vectors integral on S),
where `schrodingerAct S y Φ` is x ↦ `selfDualAddChar E` (½ y*(2x + y)_S) · Φ(x + y). Then
`dataInner` (the pairing ∫ f̄ f′) gives ⟨A_c f, A_{c′} f′⟩ = `localInner S` Ψ_c Ψ_{c′} · ⟨P^S f, P^S
f′⟩, where `localInner S` is ∫ conj(Ψ) Ψ′ over the finite adelic vectors integral off S (Ô^n having
mass one), and P^S = `V.projOn S` is the mean over y ∈ Ô^n of the finite Heisenberg operators at the
part of y above S ∪ S̄. -/
lemma dataInner_heisenbergCombination (c c' : (n → 𝔸f E) →₀ ℂ) (f f' : 𝒮 V) :
    V.dataInner (V.heisenbergCombination S c f) (V.heisenbergCombination S c' f') =
      localInner S (schrodingerCombination S c) (schrodingerCombination S c') *
        V.dataInner (V.projOn S f) (V.projOn S f') := by
  classical
  -- Expand both sides as double sums over the supports of `c` and `c'`, and compare the terms of
  -- the translates by `y` and `y + z`.
  simp [mul_mul_mul_comm,
    (integrableOn_mul (continuous_conj.comp' (locally_constant S).continuous)).const_mul,
    heisenbergCombination, ← heisenbergRep_right_rho, Finsupp.sum, mul_sum, localInner, sum_mul,
    integrable_finsetSum, integral_finsetSum, integral_const_mul]
  congr! 2 with y' - y
  obtain ⟨z, rfl⟩ := add_left_surjective y y'
  -- On the right the integrand is a character on a translate of the box.
  have inner_translates :
      ∫ x in integralBox n Sᶜ, starRingEnd ℂ (schrodingerAct S y (boxIndicator n S) x) *
          schrodingerAct S (y + z) (boxIndicator n S) x ∂latticeMeasure E n =
        boxIndicator n S.conjClosure z *
          schrodingerAct S (-y) (schrodingerAct S (y + z) (boxIndicator n S)) 0 := by
    apply fourier_boxIndicator y z
    simp [schrodingerAct, integralBox, apply_ite, ← add_assoc, ← map_add_eq_mul,
      ← inv_eq_conj, ← map_neg_eq_inv]
    grind [add_mem_cancel_left]
  -- On the left translate back by `-y`, which leaves the translation by `z` between projections.
  rw [← dataInner_rho _ (finVec (idem S.conjClosure • -y)), inner_translates]
  by_cases hz : z ∈ integralBox n S.conjClosure
  · -- `finHeisenbergOp` at `z` fixes the projected vector, and `schrodingerAct S z` fixes the box
    -- up to the same semicharacter factor.
    nth_rw 4 [← V.finHeisenbergOp_projOn hz]
    have scalar :
        (semichar (idem S.conjClosure • z) • schrodingerAct S z (boxIndicator n S)) 0 =
          boxIndicator n S 0 :=
      congrFun (schrodingerAct_boxIndicator hS hz) 0
    simp_all [mem_integralBox, idem_mul_mem_Ô, ← heisenbergRep_right_rho, Heisenberg.Rep.mul,
      Heisenberg.self_eq_one, schrodingerAct_schrodingerAct, finHeisenbergOp, smul_smul,
        idem_mul_self]
    grind
  · -- The projection kills the translate by `z`, which is not integral.
    have proj :
        V.projOn S (V.finHeisenbergOp (idem S.conjClosure • z) (V.projOn S f')) =
          boxIndicator n S.conjClosure (idem S.conjClosure • z) •
            V.finHeisenbergOp (idem S.conjClosure • z) (V.projOn S f') :=
      V.projOn_finHeisenbergOp (V.projOn_projOn f') _
    simp_all [dataInner_projOn, schrodingerAct, integralBox, apply_ite,
      finHeisenbergOp, ← heisenbergRep_right_rho, smul_smul, idem_mul_self, Heisenberg.Rep.mul]

attribute [local semireducible] _root_.GRHReadable.New.Space.schrodingerOp in
/-- The name does not depend on the choice of coefficients: for `S` disjoint from its conjugate,
the combination of translates of the indicator with coefficients `c` names
`V.heisenbergCombination S c`. -/
lemma schrodingerOp_schrodingerCombination (c : (n → 𝔸f E) →₀ ℂ) (f : 𝒮 V) :
    V.schrodingerOp S (schrodingerCombination S c) f = V.heisenbergCombination S c f := by
  -- By `dataInner_heisenbergCombination` the norm of the difference depends only on the values of
  -- `schrodingerCombination S`, and these agree on `c` and on the coefficients that `schrodingerOp`
  -- chooses.
  refine sub_eq_zero.mp (V.eq_zero_of_dataInner_self ?_)
  grind [schrodingerOp, dataInner_heisenbergCombination, LinearMap.comp_apply]

attribute [local semireducible] _root_.GRHReadable.New.Space.schrodingerOp in
/-- Let `S` be disjoint from its conjugate. Then `schrodingerOp S` of the Schrödinger translate
`schrodingerAct S y` of the indicator `boxIndicator n S` sends `f` to `V.ϱ (finVec y₊)` applied to
P^S f = `V.projOn S f`, where y₊ = `idem S.conjClosure • y` is the part of `y` at S ∪ S̄.
Multiplying by `semichar y₊` gives the same rule for `finHeisenbergOp y₊`, with the phase of
`New.semichar_smul_schrodingerAct` on the left. -/
@[local simp]
lemma schrodingerOp_schrodingerAct_boxIndicator (y : n → 𝔸f E) (f : 𝒮 V) :
    V.schrodingerOp S (schrodingerAct S y (boxIndicator n S)) f =
      V.ϱ (finVec (idem S.conjClosure • y)) (V.projOn S f) := by
  simpa [heisenbergCombination] using V.schrodingerOp_schrodingerCombination hS (.single y 1) f

end New.Space

/-!
## Names under changes of coordinates and products of data

Names on the vacuum are transported by a change of coordinates
(`New.CoordChange.map_schrodingerOp`).
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.GRHReadable.New.Space _root_.GRHReadable.New.Heisenberg

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {V : Space E n s} {V₁ : Space E n₁ s₁} {V₂ : Space E n₂ s₂}
  {S : Set (FinPlace E)} {Ψ : (n₁ → 𝔸f E) → ℂ} {Ψ' : (n₂ → 𝔸f E) → ℂ}
  {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂)

omit [Fintype n] [DecidableEq n] in
@[simp]
lemma finVec_zero : finVec (0 : n → 𝔸f E) = 0 := by simp [funext_iff, finVec]

end New

/-! ## The Weil action on names and names over disjoint sets of places -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Defs
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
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

/-- For sign vectors s on n and s′ on n′, the sign vector on n′ × n given by the products
s′(i)s(j). -/
abbrev homSigns (s : n → ℤˣ) (s' : n' → ℤˣ) : n' × n → ℤˣ := pairSign 1 s' s

section

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]

omit [Fintype n] [Fintype n'] [NumberField.IsCMField E] in
/-- Over the adeles of the field E, let `stdForm E s` be the diagonal matrix that is diag(s) at the
infinite places and the identity at the finite ones. The standard form of the product signs on
n′ × n is the Kronecker product of that of s′ and the transpose of that of s. -/
@[simp]
lemma stdForm_homSigns : stdForm E (homSigns s s') = stdForm E s' ⊗ₖ (stdForm E s)ᵀ := by
  simp [stdForm, pairSign, diagonal_kronecker_diagonal, Pi.mul_def]

/-- The homomorphism from G(s) × G(s′) to the adelic unitary group of the product signs sending
(g, h) to x ↦ hxg⁻¹ on n′ × n matrices. -/
def G.onHom : G E s × G E s' →* G E (homSigns s s') :=
  toUnitary.symm.toMonoidHom.comp
    ((U.kroneckerHom stdForm_mul_self stdForm_homSigns).comp
      (toUnitary.toMonoidHom.prodMap toUnitary.toMonoidHom))

/-- The determinant, as a homomorphism from the adelic unitary group of signs s to the group of
adeles x of E with x x̄ = 1 (the determinant of the standard form is a unit). -/
def G.det : G E s →* unitary (𝔸 E) :=
  (U.det (isUnit_stdForm.map detMonoidHom)).comp (toUnitary : G E s ≃* U (stdForm E s)).toMonoidHom

end

/-! ### Characters, the action of the pair and the theta kernel -/

end PairDefs

/-!
## Moduli prime to their conjugates and data modulo an ideal

* `New.Modulus.liftFn`: a function of vectors modulo `𝔪` read on finite adelic vectors.
-/

end New

/-!
## Lifts of functions modulo an ideal and the primitive character

For a modulus `𝔪`, a function `Ψ` on `n → 𝔪.ResidueRing` has a lift `𝔪.liftFn Ψ` to finite adelic
vectors.

* `New.Modulus.isSchwartzBruhat_liftFn`: the lift is Schwartz–Bruhat above `𝔪.places`
  (`New.IsSchwartzBruhat`).
-/

/-!
## Kronecker products of rational matrices in the coordinates of Hom(V,T)

`New.Space.hom_point_inv_mul_kronecker` reads a Kronecker product A ⊗ Bᵀ of rational matrices in the
adelic coordinates of Hom(V,T): it is (x_T⁻¹A) ⊗ (Bx_V)ᵀ, x_V and x_T being the points of V and T.
-/

end
end GRHReadable
end


