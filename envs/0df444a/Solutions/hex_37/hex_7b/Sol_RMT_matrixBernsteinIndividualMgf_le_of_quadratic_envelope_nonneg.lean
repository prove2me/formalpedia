-- Prove2me | solution 1 for RMT.matrixBernsteinIndividualMgf_le_of_quadratic_envelope_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:06.103811+00:00
-- url     : https://prove2.me/submissions/a622236a-01f1-48af-8ab0-5b8570932430

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_a6.hex_d2.Thm_RMT_matrixBernsteinVarianceSummand_sq_posSemidef_ae
import Theorems.hex_32.hex_88.Thm_RMT_matrixBernsteinIndividualMgf_le_of_quadratic_envelope
import Theorems.hex_9f.hex_b1.Thm_RMT_one_add_smul_le_exp_smul_of_posSemidef
import Theorems.hex_90.hex_d1.Thm_Matrix_integral_posSemidef_of_ae


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) {l g : ℝ}
    (hg : 0 ≤ g)
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : Integrable (X i) μ)
    (h_X2_int : Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_envelope :
      ∀ᵐ ω ∂μ,
        NormedSpace.exp (l • X i ω) ≤
          1 + l • X i ω + g • (X i ω) ^ 2) :
    matrixBernsteinIndividualMgf μ X l i ≤
      NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ) := by
  have hV_pos :
      (∫ ω, (X i ω) ^ 2 ∂μ).PosSemidef :=
    Matrix.integral_posSemidef_of_ae h_X2_int
      (matrixBernsteinVarianceSummand_sq_posSemidef_ae i hX_symmetric)
  exact matrixBernsteinIndividualMgf_le_of_quadratic_envelope μ X i
    h_exp_int h_X_int h_X2_int h_mean_zero h_envelope
    (one_add_smul_le_exp_smul_of_posSemidef hV_pos hg)
end RMT
