-- Prove2me | solution 1 for RMT.hasSubgaussianMGF_inner_of_subGaussianVectorPsi2Norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:57:51.116152+00:00
-- url     : https://prove2.me/submissions/a20d09fe-20bb-4e97-9110-ac473cc1b53e

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_18.hex_87.Thm_RMT_subGaussianVectorPsi2Norm_nonneg
import Theorems.hex_0b.hex_3a.Thm_RMT_hasSubgaussianMGF_inner_of_subGaussianVectorPsi2Norm_lt
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul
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
namespace RMT
theorem _root_.solution {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω} {R : ℝ}
    (hfin : HasFiniteSubGaussianVectorPsi2Norm X μ)
    (hR : subGaussianVectorPsi2Norm X μ ≤ R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    HasSubgaussianMGF (fun ω => inner ℝ (X ω) x) ⟨R ^ 2, sq_nonneg R⟩ μ where
  integrable_exp_mul t := by
    have hnorm_nonneg : 0 ≤ subGaussianVectorPsi2Norm X μ :=
      subGaussianVectorPsi2Norm_nonneg hfin
    have hlt : subGaussianVectorPsi2Norm X μ < R + 1 := by linarith
    exact (hasSubgaussianMGF_inner_of_subGaussianVectorPsi2Norm_lt hfin hlt hx).integrable_exp_mul t
  mgf_le t := by
    have hlim_const :
        Tendsto (fun _ : ℝ => mgf (fun ω => inner ℝ (X ω) x) μ t)
          (𝓝[>] (0 : ℝ)) (𝓝 (mgf (fun ω => inner ℝ (X ω) x) μ t)) :=
      tendsto_const_nhds
    have hlim_bound :
        Tendsto
          (fun ε : ℝ =>
            exp ((((⟨(R + ε) ^ 2, sq_nonneg (R + ε)⟩ : ℝ≥0) : ℝ) * t ^ 2) / 2))
          (𝓝[>] (0 : ℝ))
          (𝓝 (exp ((((⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0) : ℝ) * t ^ 2) / 2))) := by
      have hcont :
          ContinuousAt (fun ε : ℝ => exp (((R + ε) ^ 2) * t ^ 2 / 2)) 0 := by
        fun_prop
      simpa only [NNReal.coe_mk, add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev :
        (fun _ : ℝ => mgf (fun ω => inner ℝ (X ω) x) μ t) ≤ᶠ[𝓝[>] (0 : ℝ)]
          fun ε =>
            exp ((((⟨(R + ε) ^ 2, sq_nonneg (R + ε)⟩ : ℝ≥0) : ℝ) * t ^ 2) / 2) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : 0 < ε := by simpa using hε
      have hlt : subGaussianVectorPsi2Norm X μ < R + ε := by linarith
      exact (hasSubgaussianMGF_inner_of_subGaussianVectorPsi2Norm_lt hfin hlt hx).mgf_le t
    exact le_of_tendsto_of_tendsto hlim_const hlim_bound hev
end RMT
