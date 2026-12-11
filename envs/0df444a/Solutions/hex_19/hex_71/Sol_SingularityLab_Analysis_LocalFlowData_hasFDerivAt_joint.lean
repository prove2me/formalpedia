-- Prove2me | solution 1 for SingularityLab.Analysis.LocalFlowData.hasFDerivAt_joint
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:22:23.802256+00:00
-- url     : https://prove2.me/submissions/ca3cca25-9ee5-4f68-98e9-8e64ac603338

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Theorems.hex_c3.hex_9b.Thm_SingularityLab_Analysis_LocalFlowData_deriv_estimate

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





/-- **Joint derivative** `DΦ(t,x)(δ,h) = δ • f(α x t) + Y x t h` at interior points. -/
private theorem __p2m_sourceProof_52f524cca680dc15 (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {t : ℝ} {x : F}
    (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) (hx : x ∈ ball x₀ r) :
    HasFDerivAt (fun p : ℝ × F => α p.2 p.1)
      ((ContinuousLinearMap.fst ℝ ℝ F).smulRight (f (α x t)) +
        (Y x t).comp (ContinuousLinearMap.snd ℝ ℝ F)) (t, x) := by
  have hxc : x ∈ closedBall x₀ r := ball_subset_closedBall hx
  have htc : t ∈ Icc (t₀ - T) (t₀ + T) := Ioo_subset_Icc_self ht
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  have hc2 : 0 < c / 2 := half_pos hc
  set box := Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ r
  have hfc : ContinuousOn (fun p : ℝ × F => f (α p.2 p.1)) box :=
    D.c1.continuousOn.comp D.continuousOn_alpha (fun p hp => D.mem_W hp.2 hp.1)
  have hbox : box ∈ 𝓝 (t, x) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2)
      (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)
  have hcont : ContinuousAt (fun p : ℝ × F => f (α p.2 p.1)) (t, x) :=
    (hfc (t, x) ⟨htc, hxc⟩).continuousAt hbox
  have hN : box ∩ {p | dist (f (α p.2 p.1)) (f (α x t)) < c / 2} ∈ 𝓝 (t, x) :=
    inter_mem hbox (hcont.preimage_mem_nhds (ball_mem_nhds _ hc2))
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨δ, hδ, hdel⟩ := D.deriv_estimate hc2
  filter_upwards [ball_mem_nhds (t, x) (lt_min hη hδ)] with q hq
  obtain ⟨s, y⟩ := q
  rw [mem_ball, Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at hq
  obtain ⟨⟨hst, -⟩, ⟨hyη, hyδ⟩⟩ := hq
  have hyc : y ∈ closedBall x₀ r := (hηsub (show (s, y) ∈ ball (t, x) η by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hst, hyη⟩)).1.2
  -- the segment between `t` and `s`, at the initial point `y`
  have hseg : ∀ u ∈ uIcc t s, (u, y) ∈ box ∩ {p | dist (f (α p.2 p.1)) (f (α x t)) < c / 2} := by
    intro u hu
    apply hηsub
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨lt_of_le_of_lt ?_ hst, hyη⟩
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total t s with h | h
    · rw [uIcc_of_le h] at hu
      rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith)]; linarith [hu.2]
    · rw [uIcc_of_ge h] at hu
      rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith)]; linarith [hu.1]
  have hsegI : uIcc t s ⊆ Icc (t₀ - T) (t₀ + T) := fun u hu => (hseg u hu).1.1
  set g₁ : ℝ → F := fun u => α y u - u • f (α x t)
  have hg₁ : ∀ u ∈ uIcc t s, HasDerivWithinAt g₁ (f (α y u) - f (α x t)) (uIcc t s) u := by
    intro u hu
    have h1 := ((D.deriv y hyc u (hsegI hu)).mono hsegI).sub
      (((hasDerivAt_id u).smul_const (f (α x t))).hasDerivWithinAt (s := uIcc t s))
    exact h1.congr_deriv (by simp)
  have hg₁b : ∀ u ∈ uIcc t s, ‖f (α y u) - f (α x t)‖ ≤ c / 2 := fun u hu => by
    have := (hseg u hu).2
    simp only [Set.mem_ofPred_eq, dist_eq_norm] at this
    exact this.le
  have hmv := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le hg₁ hg₁b
    left_mem_uIcc right_mem_uIcc
  have hdata := hdel x hxc y hyc (by rwa [← dist_eq_norm]) t htc
  have hsplit : α y s - α x t -
      ((ContinuousLinearMap.fst ℝ ℝ F).smulRight (f (α x t)) +
        (Y x t).comp (ContinuousLinearMap.snd ℝ ℝ F)) ((s, y) - (t, x)) =
      (g₁ s - g₁ t) + (α y t - α x t - Y x t (y - x)) := by
    simp only [g₁, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      Prod.fst_sub, Prod.snd_sub, sub_smul]
    abel
  show ‖α y s - α x t - _‖ ≤ c * ‖(s, y) - (t, x)‖
  rw [hsplit]
  have hn1 : ‖s - t‖ ≤ ‖(s, y) - (t, x)‖ := norm_fst_le ((s, y) - (t, x))
  have hn2 : ‖y - x‖ ≤ ‖(s, y) - (t, x)‖ := norm_snd_le ((s, y) - (t, x))
  calc ‖(g₁ s - g₁ t) + (α y t - α x t - Y x t (y - x))‖
      ≤ ‖g₁ s - g₁ t‖ + ‖α y t - α x t - Y x t (y - x)‖ := norm_add_le _ _
    _ ≤ c / 2 * ‖s - t‖ + c / 2 * ‖y - x‖ := add_le_add hmv hdata
    _ ≤ c / 2 * ‖(s, y) - (t, x)‖ + c / 2 * ‖(s, y) - (t, x)‖ := by gcongr
    _ = c * ‖(s, y) - (t, x)‖ := by ring







end LocalFlowData



end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_52f524cca680dc15) := @SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_52f524cca680dc15
