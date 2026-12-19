-- Prove2me | Definitions.hex_df.hex_86.Def_CVQKD_TraceClass_PositiveSpectralSupport
-- name    : CVQKD_TraceClass_PositiveSpectralSupport
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:22.95537+00:00
-- url     : https://prove2.me/theorems/df86955b-f9b1-5dbb-8422-eb5bc5da46fc
-- title:
--   CVQKD Gaussian definitions for TraceClass / PositiveSpectralSupport
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.PositiveSpectralSupport` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The elementary eigenvector and support consequences of a positive orthonormal rank-one series in the genuine trace norm. Specifically, it provides `positive_orthonormal_series_support` (1 declaration in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.PositiveSpectralSupport` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/TraceClass/PositiveSpectralSupport.lean#L29-L72

import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_ee.hex_f6.Thm_CVQKD_TraceClass_HermitianTC_orthonormal_series_eigen
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The elementary eigenvector and support consequences of a positive
orthonormal rank-one series in the genuine trace norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.TraceClass.HermitianTC
open InnerProductSpace
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed span is precisely the orthogonal complement of the operator kernel.
Only strictly positive weights are allowed in this conclusion. -/
theorem positive_orthonormal_series_support {T : HermitianTC H} {p : I → ℝ} {e : I → H}
    (hp : ∀ i, 0 < p i) (he : Orthonormal ℂ e)
    (hs : HasSum (fun i => p i • rankOneHermitian (e i)) T) :
    (Submodule.span ℂ (Set.range e)).topologicalClosure =
      (LinearMap.ker (operator T).toLinearMap)ᗮ := by
  let P := Submodule.span ℂ (Set.range e)
  have hk : Pᗮ = LinearMap.ker (operator T).toLinearMap := by
    ext x
    constructor
    · intro hx
      change operator T x = 0
      have h := (ContinuousLinearMap.apply ℂ H x).hasSum (operatorCLM.hasSum hs)
      change HasSum (fun j => operator (p j • rankOneHermitian (e j)) x) (operator T x) at h
      have hz (j : I) : operator (p j • rankOneHermitian (e j)) x = 0 := by
        rw [map_smul, rankOneHermitian_operator]
        change (p j : ℂ) • (inner ℂ (e j) x • e j) = 0
        have hi := (Submodule.mem_orthogonal P x).mp hx (e j)
          (Submodule.subset_span ⟨j, rfl⟩)
        rw [hi, zero_smul, smul_zero]
      simp only [hz] at h
      exact h.unique hasSum_zero
    · intro hx
      change operator T x = 0 at hx
      have hi (i : I) : inner ℂ (e i) x = 0 := by
        have h : (p i : ℂ) * inner ℂ (e i) x = 0 := by
          calc
            _ = inner ℂ (operator T (e i)) x := by
              rw [orthonormal_series_eigen he hs, inner_smul_left, Complex.conj_ofReal]
            _ = inner ℂ (e i) (operator T x) := by
              simpa only [operator_adjoint] using
                (ContinuousLinearMap.adjoint_inner_left (operator T) x (e i))
            _ = 0 := by rw [hx, inner_zero_right]
        exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (hp i).ne')
      apply (Submodule.mem_orthogonal P x).mpr
      intro u hu
      induction hu using Submodule.span_induction with
      | mem v hv => obtain ⟨i, rfl⟩ := hv; exact hi i
      | zero => simp
      | add v w _ _ hv hw => simp only [inner_add_left, hv, hw, add_zero]
      | smul c v _ hv => simp only [inner_smul_left, hv, mul_zero]
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  exact congrArg Submodule.orthogonal hk

end CVQKD.TraceClass.HermitianTC


