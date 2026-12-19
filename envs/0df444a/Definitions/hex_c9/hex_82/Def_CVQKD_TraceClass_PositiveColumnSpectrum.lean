-- Prove2me | Definitions.hex_c9.hex_82.Def_CVQKD_TraceClass_PositiveColumnSpectrum
-- name    : CVQKD_TraceClass_PositiveColumnSpectrum
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:47.591612+00:00
-- url     : https://prove2.me/theorems/c9826d37-9efa-58fa-a1d2-bace10f8ff32
-- title:
--   CVQKD Gaussian definitions for TraceClass / PositiveColumnSpectrum
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.PositiveColumnSpectrum` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Normalize strictly positive columns of an already established actual trace-norm series. Zero columns are removed before square-root division. Specifically, it provides `positive_spectralResolution_of_columnGram` (1 declaration in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.PositiveColumnSpectrum` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/TraceClass/PositiveColumnSpectrum.lean#L11-L59

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_df.hex_86.Def_CVQKD_TraceClass_PositiveSpectralSupport
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Theorems.hex_ee.hex_f6.Thm_CVQKD_TraceClass_HermitianTC_orthonormal_series_eigen
import Theorems.hex_55.hex_b3.Thm_CVQKD_TraceClass_HermitianTC_rankOneHermitian_smul_complex

/-! Normalize strictly positive columns of an already established actual
trace-norm series. Zero columns are removed before square-root division. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.TraceClass.HermitianTC
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positive_spectralResolution_of_columnGram
    (p : I → ℝ) (v : I → H) (T : HermitianTC H) (hp : ∀ i, 0 ≤ p i)
    (hg : ∀ i j, inner ℂ (v i) (v j) = if i = j then (p i : ℂ) else 0)
    (hs : HasSum (fun i => rankOneHermitian (v i)) T) :
    ∃ e : {i : I // 0 < p i} → H,
      Orthonormal ℂ e ∧
      (∀ i, operator T (e i) = (p i.val : ℂ) • e i) ∧
      HasSum (fun i => p i.val • rankOneHermitian (e i)) T ∧
      (Submodule.span ℂ (Set.range e)).topologicalClosure =
        (LinearMap.ker (operator T).toLinearMap)ᗮ := by
  classical
  have hv (i : I) : ‖v i‖ ^ 2 = p i := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hg, if_pos rfl]
    rfl
  have hc {q : ℝ} (hq : 0 < q) : ‖((Real.sqrt q)⁻¹ : ℂ)‖ ^ 2 = q⁻¹ := by
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
    rw [Real.sq_sqrt hq.le]
  let e : {i : I // 0 < p i} → H := fun i => ((Real.sqrt (p i.val))⁻¹ : ℂ) • v i.val
  have he (i : {i : I // 0 < p i}) : ‖e i‖ ^ 2 = 1 := by
    rw [show e i = ((Real.sqrt (p i.val))⁻¹ : ℂ) • v i.val from rfl,
      norm_smul, mul_pow, hc i.property, hv, inv_mul_cancel₀ i.property.ne']
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
      change (Complex.ofReal ‖e i‖) ^ 2 = Complex.ofReal 1
      rw [← Complex.ofReal_pow, he]
    · have hijv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      rw [if_neg hij]
      dsimp only [e]
      rw [inner_smul_left, inner_smul_right, hg, if_neg hijv]
      simp
  have hr (i : {i : I // 0 < p i}) : p i.val • rankOneHermitian (e i) = rankOneHermitian (v i.val) := by
    dsimp only [e]
    rw [rankOneHermitian_smul_complex, hc i.property, smul_smul,
      mul_inv_cancel₀ i.property.ne', one_smul]
  have hseries : HasSum (fun i : {i : I // 0 < p i} => p i.val • rankOneHermitian (e i)) T := by
    simp only [hr]
    apply (hasSum_subtype_iff_of_support_subset (s := {i : I | 0 < p i}) ?_).mpr hs
    intro i hi
    by_contra hip
    have hz : p i = 0 := le_antisymm (le_of_not_gt hip) (hp i)
    apply hi
    apply norm_eq_zero.mp
    rw [rankOneHermitian_norm, hv, hz]
  exact ⟨e, hon, orthonormal_series_eigen hon hseries, hseries,
    positive_orthonormal_series_support (fun i => i.property) hon hseries⟩

end CVQKD.TraceClass.HermitianTC


