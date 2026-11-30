-- Prove2me | solution 1 for RMT.HasIndependentMeanZeroSubGaussianUpperTriangle.finite_psi2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:28:40.839134+00:00
-- url     : https://prove2.me/submissions/3c21aa09-7a79-4f33-9a8f-884bb219fcbd

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm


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
    HasFiniteSubGaussianPsi2Norm (A i j) μ := by
  by_cases hij : i ≤ j
  · exact hA.finite_psi2_upper i j hij
  · have hji : j ≤ i := le_of_not_ge hij
    obtain ⟨K, hK_pos, hK_mgf⟩ := hA.finite_psi2_upper j i hji
    refine ⟨K, hK_pos, ?_⟩
    exact hK_mgf.congr (ae_of_all μ fun ω => (hA.symmetric ω i j).symm)
end HasIndependentMeanZeroSubGaussianUpperTriangle
end RMT
