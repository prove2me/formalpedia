-- Prove2me | solution 1 for RMT.exists_quarter_centeredMatrixBilinearNet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:04.883853+00:00
-- url     : https://prove2.me/submissions/b4efc36c-762c-48a8-96db-6a6cdbecd817

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_fb.hex_92.Thm_RMT_exists_centeredMatrixBilinearNet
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
theorem _root_.solution (m n : ℕ) :
    ∃ N : CenteredMatrixBilinearNet m n (1 / 4),
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n))) ∧
      (N.codomainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin m))) := by
  obtain ⟨N, hdomain, hcodomain⟩ :=
    exists_centeredMatrixBilinearNet (m := m) (n := n)
      (by norm_num : 0 < (1 / 4 : ℝ))
  refine ⟨N, ?_, ?_⟩
  · simpa [show (4 : ℝ)⁻¹ / 2 = (8 : ℝ)⁻¹ by norm_num] using hdomain
  · simpa [show (4 : ℝ)⁻¹ / 2 = (8 : ℝ)⁻¹ by norm_num] using hcodomain
end RMT
