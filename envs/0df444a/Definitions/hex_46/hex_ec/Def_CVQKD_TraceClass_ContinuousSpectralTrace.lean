-- Prove2me | Definitions.hex_46.hex_ec.Def_CVQKD_TraceClass_ContinuousSpectralTrace
-- name    : CVQKD_TraceClass_ContinuousSpectralTrace
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:12:58.132875+00:00
-- url     : https://prove2.me/theorems/46ec4556-a276-513b-b3d2-f3e6338729fa
-- title:
--   CVQKD Gaussian definitions for TraceClass / ContinuousSpectralTrace
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.ContinuousSpectralTrace` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. A narrow real continuous-functional-calculus eigenvector and trace interface. All infinite sums are mapped by proved continuous maps in the genuine trace norm. Specifically, it provides `cfcHom_eigenvector`, `cfc_eigenvector`, `real_eigenvalue_mem_spectrum`, `spectral_sandwich_trace_hasSum` (4 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.ContinuousSpectralTrace` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/TraceClass/ContinuousSpectralTrace.lean#L15-L80

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! A narrow real continuous-functional-calculus eigenvector and trace interface.
All infinite sums are mapped by proved continuous maps in the genuine trace norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem real_eigenvalue_mem_spectrum {T : H →L[ℂ] H} {μ : ℝ} {v : H}
    (hv : v ≠ 0) (he : T v = (μ : ℂ) • v) : μ ∈ spectrum ℝ T := by
  apply (spectrum.algebraMap_mem_iff ℂ).mp
  rw [ContinuousLinearMap.spectrum_eq]
  exact (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩).mem_spectrum

theorem cfcHom_eigenvector {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ T) {v : H} (he : T v = (μ : ℂ) • v)
    (f : C(spectrum ℝ T, ℝ)) :
    cfcHom hT f v = (f ⟨μ,hμ⟩ : ℂ) • v := by
  let P := fun f : C(spectrum ℝ T, ℝ) => cfcHom hT f v = (f ⟨μ,hμ⟩ : ℂ) • v
  have hid : P ((ContinuousMap.id ℝ).restrict (spectrum ℝ T)) := by
    dsimp only [P]
    rw [cfcHom_id]
    exact he
  apply ContinuousMap.induction_on_of_compact (p := P) ?_ hid ?_ ?_ ?_ ?_ f
  · intro r
    change cfcHom hT (algebraMap ℝ C(spectrum ℝ T, ℝ) r) v = (r : ℂ) • v
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_apply,
      one_apply_eq_self]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) r v
  · simpa only [star_trivial] using hid
  · intro f g hf hg
    dsimp only [P] at hf hg ⊢
    rw [map_add, add_apply, hf, hg]
    simp [add_smul]
  · intro f g hf hg
    dsimp only [P] at hf hg ⊢
    rw [map_mul]
    change cfcHom hT f (cfcHom hT g v) = ((f * g) ⟨μ,hμ⟩ : ℂ) • v
    rw [hg, map_smul, hf]
    simp only [ContinuousMap.mul_apply, Complex.ofReal_mul, smul_smul]
    rw [mul_comm]
  · intro f hf
    have h₁ : Continuous (fun g : C(spectrum ℝ T, ℝ) => cfcHom hT g v) :=
      (cfcHom_continuous hT).clm_apply continuous_const
    have h₂ : Continuous (fun g : C(spectrum ℝ T, ℝ) => (g ⟨μ,hμ⟩ : ℂ) • v) := by
      fun_prop
    exact (isClosed_iff_frequently.mp (isClosed_eq h₁ h₂)) f hf

theorem cfc_eigenvector {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {μ : ℝ} {v : H} (he : T v = (μ : ℂ) • v)
    (f : ℝ → ℝ) (hf : Continuous f) : cfc f T v = (f μ : ℂ) • v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [cfc_apply f T hT hf.continuousOn]
    exact cfcHom_eigenvector hT (real_eigenvalue_mem_spectrum hv he) he _

theorem spectral_sandwich_trace_hasSum (ρ : HermitianTC H) (hρ : Positive ρ)
    (p : I → ℝ) (e : I → H) (hon : Orthonormal ℂ e)
    (he : ∀ i, operator ρ (e i) = (p i : ℂ) • e i)
    (hs : HasSum (fun i => p i • rankOneHermitian (e i)) ρ)
    (f : ℝ → ℝ) (hf : Continuous f) :
    HasSum (fun i => p i * (f (p i)) ^ 2)
      (realTrace (sandwichMap (cfc f (operator ρ)) ρ)) := by
  have h := traceCLM.hasSum ((sandwichCLM (cfc f (operator ρ))).hasSum hs)
  convert h using 1
  · funext i
    change p i * (f (p i)) ^ 2 =
      realTrace (sandwichMap (cfc f (operator ρ)) (p i • rankOneHermitian (e i)))
    rw [map_smul, sandwichMap_rankOneHermitian,
      cfc_eigenvector hρ.isSelfAdjoint (he i) f hf]
    simp only [map_smul, rankOneHermitian_trace, norm_smul, hon.norm_eq_one i,
      mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  · rfl

end CVQKD.TraceClass.HermitianTC


