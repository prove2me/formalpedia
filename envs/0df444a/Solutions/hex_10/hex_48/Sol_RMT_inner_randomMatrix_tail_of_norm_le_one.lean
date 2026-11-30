-- Prove2me | solution 1 for RMT.inner_randomMatrix_tail_of_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:00:25.011623+00:00
-- url     : https://prove2.me/submissions/a58149d1-77f5-49e5-bc50-6d5745252a5a

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_c9.hex_7f.Thm_RMT_inner_randomMatrix_hasSubgaussianMGF_of_norm_le_one
import Theorems.hex_bd.hex_51.Thm_RMT_HasSubgaussianMGF_measure_abs_ge_le

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (hK : 0 < K)
    (h_indep : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ)
    (hA_subG : ∀ i j, HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hu : 0 < u) :
    (μ {ω | u ≤ |inner ℝ ((randomMatrix A ω).toEuclideanLin x) y|}).toReal ≤
      2 * exp (-u ^ 2 / (2 * K ^ 2)) := by
  exact HasSubgaussianMGF.measure_abs_ge_le hK
    (inner_randomMatrix_hasSubgaussianMGF_of_norm_le_one
      (A := A) (μ := μ) (K := K) h_indep hA_subG hx hy) hu
end RMT
