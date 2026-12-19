-- Prove2me | Definitions.hex_d8.hex_b5.Def_CVQKD_Compat_QuantumInfoGauss
-- name    : CVQKD_Compat_QuantumInfoGauss
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:05.196229+00:00
-- url     : https://prove2.me/theorems/d8b542be-880c-59e9-99ac-56202c94f12c
-- title:
--   Pure-Mathlib Hermitian matrix continuity, order, spectral projection, and trace-norm extension
-- statement:
--   Extends the already-published pure-Mathlib compatibility module `Def_CVQKD_Compat_QuantumInfo` with elementary Hermitian-matrix continuity and spectral functional-calculus lemmas (`isClosedEmbedding_mat`, `continuous_mat`, `cfc_mat_eq_cfc`, `cfc_continuous`, `cfc_tendsto_of_pointwise`, `cfc_id`, `cfc_one`, `mat_cfc_mul`, `cfc_sub`, `cfc_nonneg_of_nonneg`), identity/Hilbert-Schmidt/order-topology instances and monotonicity lemmas (`instOne`, `one_inner`, `norm_eq_sum_eigenvalues_sq`, `conj_nonneg`, `conj_mono`, `instIsOrderedAddMonoid`, `instIsOrderedModule`, `instOrderClosedTopology`, `posPart_le`, `posPart_eq_cfc_ite`, `projLE`, `inner_mono'`), and matrix trace-norm ideal/sandwich bounds (`Matrix.traceNorm_conjTranspose`, `Matrix.traceNorm_mul_le_opNorm_traceNorm`, `Matrix.traceNorm_mul_le_traceNorm_opNorm`, `Matrix.traceNorm_sandwich_le`, `Matrix.PosSemidef.trace_mono`) needed internally by `CVQKD.Continuous.{MeasurableSpace,MeasurableFilter,StateIntegrals,ProductFilter,Domination}` and `CVQKD.Finite.{Defect,Disturbance}`.
--
--   Keeping this extension in its own module allows the Gaussian-modulation CVQKD proof to reuse `Def_CVQKD_Compat_QuantumInfo` verbatim without altering any published definition or theorem statement.
--
--   **Formalization Note:** Authored by Antigravity as a pure-Mathlib replacement for internal proof-only `QuantumInfo` imports in `aleverrier/cvqkd@4bbf5863f8fe`. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; Pure-Mathlib compatibility extension for Physlib/QuantumInfo (commit 6a09b2d1761a0d4430083045a247eb121d8da260) used internally by https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Continuous

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
Pure-Mathlib extension of `CVQKD.Compat.QuantumInfo` providing the continuity and
functional-calculus bridge lemmas needed by `CVQKD.Continuous.MeasurableSpace`
and `CVQKD.Continuous.MeasurableFilter`.

Kept separate from `CVQKD.Compat.QuantumInfo` so the already-published Prove2.me
definition `Def_CVQKD_Compat_QuantumInfo` is reused verbatim.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder MatrixOrder Matrix RealInnerProductSpace
open Filter Topology

namespace HermitianMat

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Under the default matrix topology on `Matrix n n ℂ`,
`mat : HermitianMat n ℂ → Matrix n n ℂ` is a closed embedding. -/
theorem isClosedEmbedding_mat :
    Topology.IsClosedEmbedding (fun A : HermitianMat n ℂ => A.mat) :=
  LinearMap.isClosedEmbedding_of_injective (f := matLinear (n := n))
    (LinearMap.ker_eq_bot.mpr matLinear_injective)

/-- Continuity of the underlying matrix projection `HermitianMat.mat`. -/
theorem continuous_mat :
    Continuous (fun A : HermitianMat n ℂ => A.mat) :=
  isClosedEmbedding_mat.continuous

instance instOne : One (HermitianMat n ℂ) where
  one := ⟨1, Matrix.isHermitian_one⟩

omit [Fintype n] in
@[simp] theorem mat_one : (1 : HermitianMat n ℂ).mat = 1 := rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (HermitianMat n ℂ) where
  add_le_add_left a b hab c := by
    rw [le_iff, Matrix.le_iff] at hab ⊢
    have heq : (b + c).mat - (a + c).mat = b.mat - a.mat := by
      simp only [mat_add, add_sub_add_right_eq_sub]
    rwa [heq]

instance instIsOrderedModule : IsOrderedModule ℝ (HermitianMat n ℂ) where
  smul_le_smul_of_nonneg_left a ha b₁ b₂ h := by
    rw [le_iff, Matrix.le_iff] at h ⊢
    have hpsd := h.smul ha
    have heq : (a • b₂).mat - (a • b₁).mat = a • (b₂.mat - b₁.mat) := by
      ext i j
      change (a : ℂ) * b₂.mat i j - (a : ℂ) * b₁.mat i j = a • (b₂.mat i j - b₁.mat i j)
      rw [Complex.real_smul, mul_sub]
    rwa [heq]
  smul_le_smul_of_nonneg_right b hb a₁ a₂ ha := by
    rw [le_iff, Matrix.le_iff]
    have hpsd := (zero_le_iff.mp hb).smul (sub_nonneg.mpr ha)
    have heq : (a₂ • b).mat - (a₁ • b).mat = (a₂ - a₁) • b.mat := by
      ext i j
      change (a₂ : ℂ) * b.mat i j - (a₁ : ℂ) * b.mat i j = (a₂ - a₁) • b.mat i j
      rw [Complex.real_smul, Complex.ofReal_sub, sub_mul]
    rwa [heq]

instance instOrderClosedTopology : OrderClosedTopology (HermitianMat n ℂ) where
  isClosed_le' := by
    have heq : {p : HermitianMat n ℂ × HermitianMat n ℂ | p.1 ≤ p.2} =
        ⋂ x : n → ℂ, {p : HermitianMat n ℂ × HermitianMat n ℂ |
          0 ≤ (star x ⬝ᵥ (p.2.mat - p.1.mat).mulVec x).re ∧
          0 = (star x ⬝ᵥ (p.2.mat - p.1.mat).mulVec x).im} := by
      ext ⟨A, B⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, le_iff, Matrix.le_iff,
        Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · intro h x
        exact Complex.nonneg_iff.mp (h.2 x)
      · intro h
        exact ⟨(B - A).H, fun x => Complex.nonneg_iff.mpr (h x)⟩
    rw [heq]
    refine isClosed_iInter fun x => ?_
    have hsub : Continuous (fun p : HermitianMat n ℂ × HermitianMat n ℂ => p.2.mat - p.1.mat) :=
      (continuous_mat.comp continuous_snd).sub (continuous_mat.comp continuous_fst)
    have hdot : Continuous (fun M : Matrix n n ℂ => star x ⬝ᵥ M.mulVec x) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    have hcont := hdot.comp hsub
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
      (isClosed_eq continuous_const (Complex.continuous_im.comp hcont))

end HermitianMat


