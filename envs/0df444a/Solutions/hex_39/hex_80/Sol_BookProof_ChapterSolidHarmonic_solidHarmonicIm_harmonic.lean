-- Prove2me | solution 1 for BookProof.ChapterSolidHarmonic.solidHarmonicIm_harmonic
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:47:13.414987+00:00
-- url     : https://prove2.me/submissions/0166f93e-78c9-4b3a-a0dc-9c4d5dd11194

-- Generated from ChapterSolidHarmonic.lean — solution of BookProof.ChapterSolidHarmonic.solidHarmonicIm_harmonic
import Mathlib
import Definitions.hex_71.hex_b7.Def_ChapterSolidHarmonic
import Theorems.hex_65.hex_da.Thm_BookProof_ChapterSolidHarmonic_contDiff_angularIm
import Theorems.hex_24.hex_d8.Thm_BookProof_ChapterSolidHarmonic_angularIm_harmonic
import Theorems.hex_bf.hex_06.Thm_BookProof_ChapterSolidHarmonic_angularIm_euler
import Theorems.hex_ae.hex_f6.Thm_BookProof_ChapterSolidHarmonic_angularIm_axis
import Theorems.hex_db.hex_a8.Thm_BookProof_ChapterSolidHarmonic_laplacian_angular_mul_sum
import Theorems.hex_72.hex_2e.Thm_BookProof_ChapterSolidHarmonic_legendre_rec_factored
import Definitions.hex_ac.hex_20.Def_ChapterRadialLaplacian
import Definitions.hex_25.hex_b8.Def_ChapterLaplacianProduct
import Definitions.hex_99.hex_1d.Def_ChapterSolidHarmonicTools
import Definitions.hex_43.hex_db.Def_ChapterLegendrePolynomial
open BookProof.ChapterSolidHarmonic




open Laplacian InnerProductSpace Polynomial
open BookProof.ChapterRadialLaplacian BookProof.ChapterLaplacianProduct
open BookProof.ChapterSolidHarmonicTools BookProof.ChapterLegendrePolynomial
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1000000 in
theorem solution {u v e : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : ‖e‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (hue : ⟪u, e⟫_ℝ = 0) (hve : ⟪v, e⟫_ℝ = 0)
    (h3 : Module.finrank ℝ E = 3) {l μ : ℕ} (hμ : μ ≤ l) (x : E) :
    (Δ (solidHarmonicIm u v e l μ)) x = 0 := by

  have hfun : solidHarmonicIm u v e l μ
      = fun y : E => ∑ m ∈ Finset.range ((l - μ) / 2 + 1),
          (derivative^[μ] (legendre l)).coeff (l - μ - 2 * m)
            * (angularIm u v μ y * ((⟪e, y⟫_ℝ) ^ (l - μ - 2 * m) * (‖y‖ ^ 2) ^ m)) := by
    funext y
    rw [solidHarmonicIm, radialFactor, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hfun]
  exact laplacian_angular_mul_sum he (l - μ) h3 (contDiff_angularIm u v μ).contDiffAt
    (angularIm_harmonic hu hv huv μ x) (angularIm_euler u v μ x) (angularIm_axis hue hve μ x) _
    (legendre_rec_factored hμ)
