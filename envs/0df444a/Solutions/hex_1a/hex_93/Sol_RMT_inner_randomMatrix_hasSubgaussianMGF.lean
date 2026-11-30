-- Prove2me | solution 1 for RMT.inner_randomMatrix_hasSubgaussianMGF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:10.176158+00:00
-- url     : https://prove2.me/submissions/1bdb4685-a99f-467c-aff5-d055442b9351

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_ff.hex_e6.Thm_RMT_inner_randomMatrix_hasSubgaussianMGF_explicit
import Theorems.hex_64.hex_cc.Thm_RMT_bilinear_coeff_variance_proxy_eq
import Theorems.hex_24.hex_82.Thm_HansonWright_hasSubgaussianMGF_mono_param
import Theorems.hex_ab.hex_de.Thm_hasSubgaussianMGF_mono_param


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (h_indep : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ)
    (hA_subG : ∀ i j, HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasSubgaussianMGF
      (fun ω => inner ℝ ((randomMatrix A ω).toEuclideanLin x) y)
      ⟨K ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2,
        mul_nonneg (mul_nonneg (sq_nonneg K) (sq_nonneg ‖x‖)) (sq_nonneg ‖y‖)⟩ μ := by
  have h :=
    inner_randomMatrix_hasSubgaussianMGF_explicit
      (A := A) (μ := μ) (K := K) h_indep hA_subG x y
  refine HansonWright.hasSubgaussianMGF_mono_param h ?_
  change (((∑ p : Fin m × Fin n,
      Real.toNNReal ((x p.2 * y p.1) ^ 2) * Real.toNNReal (K ^ 2)) : ℝ≥0) : ℝ) ≤
    K ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2
  rw [bilinear_coeff_variance_proxy_eq]
end RMT
