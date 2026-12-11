-- Prove2me | solution 1 for SingularityLab.Analysis.LocalFlowData.contDiffOn_flow
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:23:25.042189+00:00
-- url     : https://prove2.me/submissions/708cd6c8-c878-47ae-b335-5a4e6519e622

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Theorems.hex_b6.hex_1d.Thm_SingularityLab_Analysis_LocalFlowData_continuousOn_Y
import Theorems.hex_19.hex_71.Thm_SingularityLab_Analysis_LocalFlowData_hasFDerivAt_joint

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData

section




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]





namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}

private theorem mem_W (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F} (hx : x ∈ closedBall x₀ r)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) : α x t ∈ W :=
  D.hRW (D.mem x hx t ht)













end LocalFlowData

end SingularityLab.Analysis

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}



/-- Joint continuity of the flow on the closed box. -/
private theorem continuousOn_alpha (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) :
    ContinuousOn (fun p : ℝ × F => α p.2 p.1) (Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ r) := by
  have h : ContinuousOn (fun q : F × ℝ => α q.1 q.2) (closedBall x₀ r ×ˢ Icc (t₀ - T) (t₀ + T)) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith (fun q : F × ℝ => α q.1 q.2) L'
      (fun x hx => fun t ht => (D.deriv x hx t ht).continuousWithinAt) (fun t ht => D.lip t ht)
  exact h.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)







/-- **Joint `C¹`** of the flow on the open box. -/
private theorem __p2m_sourceProof_e1989e1ee74290fe (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) :
    ContDiffOn ℝ 1 (fun p : ℝ × F => α p.2 p.1) (Ioo (t₀ - T) (t₀ + T) ×ˢ ball x₀ r) := by
  have hopen : IsOpen (Ioo (t₀ - T) (t₀ + T) ×ˢ ball x₀ r) := isOpen_Ioo.prod isOpen_ball
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun p hp => (D.hasFDerivAt_joint hp.1 hp.2).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  have hsub : Ioo (t₀ - T) (t₀ + T) ×ˢ ball x₀ r ⊆ Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ r :=
    prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hfc : ContinuousOn (fun p : ℝ × F => f (α p.2 p.1))
      (Ioo (t₀ - T) (t₀ + T) ×ˢ ball x₀ r) :=
    (D.c1.continuousOn.comp D.continuousOn_alpha (fun p hp => D.mem_W hp.2 hp.1)).mono hsub
  have h1 : ContinuousOn (fun p : ℝ × F => (ContinuousLinearMap.fst ℝ ℝ F).smulRight
      (f (α p.2 p.1))) (Ioo (t₀ - T) (t₀ + T) ×ˢ ball x₀ r) :=
    (ContinuousLinearMap.smulRightL ℝ (ℝ × F) F (ContinuousLinearMap.fst ℝ ℝ F)).continuous.comp_continuousOn hfc
  have h2 : ContinuousOn (fun p : ℝ × F => (Y p.2 p.1).comp (ContinuousLinearMap.snd ℝ ℝ F))
      (Ioo (t₀ - T) (t₀ + T) ×ˢ ball x₀ r) :=
    (D.continuousOn_Y.mono hsub).clm_comp continuousOn_const
  exact (h1.add h2).congr fun p hp => (D.hasFDerivAt_joint hp.1 hp.2).fderiv





end LocalFlowData



end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_e1989e1ee74290fe) := @SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_e1989e1ee74290fe
