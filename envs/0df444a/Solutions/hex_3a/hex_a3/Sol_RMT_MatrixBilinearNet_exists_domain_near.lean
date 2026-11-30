-- Prove2me | solution 1 for RMT.MatrixBilinearNet.exists_domain_near
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:28:55.965832+00:00
-- url     : https://prove2.me/submissions/a7092ef3-f1fc-4208-81c4-72355ce0d11a

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
namespace MatrixBilinearNet
theorem _root_.solution {m n : ℕ} {ε : ℝ}
    (N : MatrixBilinearNet m n ε) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ euclideanUnitSphere n) :
    ∃ x₀ ∈ N.domainNet, ‖x - x₀‖ ≤ ε := by
  obtain ⟨x₀, hx₀, hball⟩ := Set.mem_iUnion₂.mp (N.domain_isNet hx)
  exact ⟨x₀, hx₀, by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hball⟩
end MatrixBilinearNet
end RMT
