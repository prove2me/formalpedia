-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fct_theta_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:04:26.850835+00:00
-- url     : https://prove2.me/submissions/c768c0a7-d250-400e-9f82-02765d2352f7

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
import Theorems.hex_92.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_fct_Hlam_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open CompactHaarProbability
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) {r : L2 ε}
    (hr : r ∈ Hlam ε Ψ v₀) (e p : T.V) : fctTheta T r e p ∈ Hlam ε Ψ v₀ := by
  rw [← Submodule.orthogonal_orthogonal (Hlam ε Ψ v₀), Submodule.mem_orthogonal]
  intro z hz
  unfold fctTheta
  rw [← integral_inner (fct_integrable (fct_cont_integrand r e p))]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)).trans (integral_zero _ _)
  show ⟪z, ⟪T.op k e, p⟫_ℂ • rreg ε (S7.toMK k) r⟫_ℂ = 0
  rw [inner_smul_right, Submodule.inner_left_of_mem_orthogonal
    (fct_Hlam_stable hgap hP hv₀ (fct_toMK_mem k) hr) hz, mul_zero]
end ReciprocityTheory.ChartRestriction.DS
