-- Prove2me | solution 1 for positive_tangent_sampling_concentration_implies_least_squares_certificate_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-06-14T22:19:00.059933+00:00
-- url     : https://prove2.me/submissions/455f8774-5e1a-41ec-95a8-0aaba9423603

import Theorems.hex_fc.hex_ed.Thm_tangent_sampling_concentration_implies_tangent_sampling_surjective_on_tangent
import Theorems.hex_d7.hex_d5.Thm_sign_matrix_mem_tangent_space
import Theorems.hex_23.hex_09.Thm_tangent_sampling_surjectivity_gives_supported_tangent_certificate
import Theorems.hex_da.hex_89.Thm_supported_tangent_certificate_set_has_frobenius_minimizer
import Definitions.hex_8d.hex_07.Def_matrix_completion_tangent

open MatrixCompletion


open MatrixCompletion

/-- Build a supported tangent certificate from surjectivity, then choose the
Frobenius-minimal one. -/
theorem solution
    {n₁ n₂ r : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ}
    (Omega : Finset (Fin n₁ × Fin n₂)) (S : SVD M r) (p : ℝ) :
    0 < p →
    TangentSamplingConcentration Omega S p ((1 : ℝ) / 2) →
    ∃ Y : Matrix (Fin n₁) (Fin n₂) ℝ, LeastSquaresDualCertificate Omega S Y := by
  intro hp hConcentration
  have hSurjective :=
    tangent_sampling_concentration_implies_tangent_sampling_surjective_on_tangent
      Omega S p hp hConcentration
  have hSign := sign_matrix_mem_tangent_space S
  have hSupported :=
    tangent_sampling_surjectivity_gives_supported_tangent_certificate
      S Omega hSurjective hSign
  exact supported_tangent_certificate_set_has_frobenius_minimizer S Omega hSupported
