-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.sum
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:28:13.146394+00:00
-- url     : https://prove2.me/submissions/3aab9568-6978-4268-9637-f917ea88129b

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]



namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] (M : LorentzMetricC2 E)









@[simp] private theorem riemOp_apply (x v w u : E) : M.riemOp x v w u = M.riem x u v w := rfl









end LorentzMetricC2



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}



















/-- `R(Σ c_j v_j, T) T = Σ c_j R(v_j, T) T`. -/
private theorem riem_sum (x T : E) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    M.riem x (∑ j ∈ s, c j • v j) T T = ∑ j ∈ s, c j • M.riem x (v j) T T := by
  have h := map_sum (M.riemOp x T T) (fun j => c j • v j) s
  simp only [riemOp_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := (M.riemOp x T T).map_smul (c j) (v j)
  simp only [riemOp_apply] at h2
  exact h2















variable {M}















private theorem covD_sum {γ : ℝ → E} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (J : ι → ℝ → E) {t : ℝ}
    (hJ : ∀ j ∈ s, DifferentiableAt ℝ (J j) t) :
    M.covD γ (fun τ => ∑ j ∈ s, c j • J j τ) t = ∑ j ∈ s, c j • M.covD γ (J j) t := by
  have h : HasDerivAt (fun τ => ∑ j ∈ s, c j • J j τ) (∑ j ∈ s, c j • deriv (J j) t) t :=
    HasDerivAt.fun_sum fun j hj => (hJ j hj).hasDerivAt.const_smul (c j)
  simp only [covD, h.deriv, map_sum, map_smul, smul_add, Finset.sum_add_distrib]

/-- **Linear combinations of Jacobi fields are Jacobi fields** (on an open set). -/
private theorem IsJacobiField.__p2m_sourceProof_d9bb8b506a3c2838 {γ : ℝ → E} {S : Set ℝ} (hS : IsOpen S) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) {J : ι → ℝ → E} (hJ : ∀ j ∈ s, M.IsJacobiField γ (J j) S) :
    M.IsJacobiField γ (fun τ => ∑ j ∈ s, c j • J j τ) S := by
  intro t ht
  have hev : M.covD γ (fun τ => ∑ j ∈ s, c j • J j τ) =ᶠ[𝓝 t]
      fun τ => ∑ j ∈ s, c j • M.covD γ (J j) τ :=
    Filter.mem_of_superset (hS.mem_nhds ht) fun τ hτ =>
      covD_sum s c J fun j hj => (hJ j hj τ hτ).1
  have hd : HasDerivAt (fun τ => ∑ j ∈ s, c j • M.covD γ (J j) τ)
      (∑ j ∈ s, c j • deriv (M.covD γ (J j)) t) t :=
    HasDerivAt.fun_sum fun j hj => (hJ j hj t ht).2.1.hasDerivAt.const_smul (c j)
  refine ⟨(HasDerivAt.fun_sum fun j hj => (hJ j hj t ht).1.hasDerivAt.const_smul (c j)).differentiableAt,
    (hd.congr_of_eventuallyEq hev).differentiableAt, ?_⟩
  have h1 : M.covD γ (M.covD γ fun τ => ∑ j ∈ s, c j • J j τ) t =
      ∑ j ∈ s, c j • M.covD γ (M.covD γ (J j)) t := by
    have e1 : M.covD γ (M.covD γ fun τ => ∑ j ∈ s, c j • J j τ) t =
        deriv (M.covD γ fun τ => ∑ j ∈ s, c j • J j τ) t +
          M.Γ (γ t) (deriv γ t) (M.covD γ (fun τ => ∑ j ∈ s, c j • J j τ) t) := rfl
    have e2 : ∀ j, M.covD γ (M.covD γ (J j)) t =
        deriv (M.covD γ (J j)) t + M.Γ (γ t) (deriv γ t) (M.covD γ (J j) t) := fun j => rfl
    rw [e1, hev.deriv_eq, hd.deriv, hev.self_of_nhds]
    simp only [e2, map_sum, map_smul, smul_add, Finset.sum_add_distrib]
  rw [h1]
  have h2 : M.riem (γ t) (∑ j ∈ s, c j • J j t) (deriv γ t) (deriv γ t) =
      ∑ j ∈ s, c j • M.riem (γ t) (J j t) (deriv γ t) (deriv γ t) := M.riem_sum _ _ s c _
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← smul_add, (hJ j hj t ht).2.2, smul_zero]

variable (M)









end LorentzMetricC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.__p2m_sourceProof_d9bb8b506a3c2838) := @SingularityLab.Geometry.LorentzMetricC2.IsJacobiField.__p2m_sourceProof_d9bb8b506a3c2838
