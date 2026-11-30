-- Prove2me | solution 1 for RMT.matrixBernsteinIndividualMgf_bounds_of_mgfRate_scalar_envelope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:42.095223+00:00
-- url     : https://prove2.me/submissions/5532dc44-29e9-4261-8ab4-98221f390905

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_73.hex_e4.Thm_RMT_matrixBernsteinIndividualMgf_le_of_mgfRate_scalar_envelope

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
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hden : 0 ≤ 1 - |l| * K / 3) (hK : 0 ≤ K)
    (h_exp_int : ∀ i, Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : ∀ i, Integrable (X i) μ)
    (h_X2_int : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hscalar :
      ∀ x : ℝ, |x| ≤ K →
        Real.exp (l * x) ≤ 1 + l * x + matrixBernsteinMgfRate K l * x ^ 2) :
    ∀ i,
      matrixBernsteinIndividualMgf μ X l i ≤
        NormedSpace.exp
          (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ) := by
  intro i
  exact matrixBernsteinIndividualMgf_le_of_mgfRate_scalar_envelope μ X i
    hden hK (h_exp_int i) (h_X_int i) (h_X2_int i) (h_mean_zero i)
    (hX_symmetric i) (h_norm_bound i) hscalar
end RMT
