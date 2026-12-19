-- Prove2me | solution 1 for CVQKD.Resolution.exists_bound_mixed_kernel_phase
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:58.508792+00:00
-- url     : https://prove2.me/submissions/c3a5177e-3069-4d6d-9cb4-f26626fae45c

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_de.hex_e4.Thm_CVQKD_Resolution_exists_bound_mixed_kernel
import Theorems.hex_97.hex_52.Thm_CVQKD_Resolution_matrixBall_smul_mem
import Mathlib.Topology.Order.Compact

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open Set Matrix Topology Filter
namespace CVQKD.Resolution
open CVQKD.Fock

/-- Swapping the kernel arguments conjugates its value and preserves its norm. -/
private theorem norm_mixed_kernel_swap (n : ℕ) (A Z : ParameterMatrix) :
    ‖((1 - Zᴴ * A).det)⁻¹ ^ n‖ = ‖((1 - Aᴴ * Z).det)⁻¹ ^ n‖ := by
  have hm : 1 - Zᴴ * A = (1 - Aᴴ * Z)ᴴ := by simp
  rw [hm, Matrix.det_conjTranspose]
  simp
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open Set Matrix Topology Filter
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n : ℕ) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) :
    ∃ C : ℝ, ∀ Z ∈ matrixBall, ∀ t : ℂ, ‖t‖ = 1 →
      ‖((1 - Zᴴ * (t • A)).det)⁻¹ ^ n‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_mixed_kernel n A hA
  refine ⟨C, fun Z hZ t ht => ?_⟩
  rw [norm_mixed_kernel_swap]
  have htz : star t • Z ∈ matrixBall :=
    matrixBall_smul_mem Z hZ (star t) (by simpa only [norm_star] using ht.le)
  simpa only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul] using
    hC (star t • Z) htz
