-- Prove2me | solution 1 for RMT.HasIndependentMeanZeroSubGaussianUpperTriangle.mean_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:37.929416+00:00
-- url     : https://prove2.me/submissions/fe9845db-0dd4-4f06-947d-cb12b0212191

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
namespace HasIndependentMeanZeroSubGaussianUpperTriangle
theorem _root_.solution {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω}
    (hA : HasIndependentMeanZeroSubGaussianUpperTriangle A μ) (i j : Fin n) :
    ∫ ω, A i j ω ∂μ = 0 := by
  by_cases hij : i ≤ j
  · exact hA.mean_zero_upper i j hij
  · have hji : j ≤ i := le_of_not_ge hij
    calc
      ∫ ω, A i j ω ∂μ = ∫ ω, A j i ω ∂μ := by
        exact integral_congr_ae (ae_of_all μ fun ω => hA.symmetric ω i j)
      _ = 0 := hA.mean_zero_upper j i hji
end HasIndependentMeanZeroSubGaussianUpperTriangle
end RMT
