-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.sigLam_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:04:36.950142+00:00
-- url     : https://prove2.me/submissions/1ad01c96-1c3f-4678-bef8-b5be564a1a48

import Definitions.hex_b8.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_ContinuousDSWOrbit
import Definitions.hex_9b.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_FinAlgSepKG
import Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_fd.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SigLamSmoothOfGenSub
import Theorems.hex_79.hex_1e.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_sigLam_smooth_of_genSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
  {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution (z : Hlam ε Ψ v₀)
    (hz : ∀ y, IsSmoothVecU ε (sigLam ε Ψ v₀) y → inner ℂ y z = 0) : z = 0 := by
  have hcl : IsClosed {v : L2 ε | inner ℂ v (z : L2 ε) = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : (((genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)).map (smD ε (rreg ε)).subtype : Submodule ℂ (L2 ε)) :
      Set (L2 ε)) ⊆ {v : L2 ε | inner ℂ v (z : L2 ε) = 0} := by
    rintro v ⟨y, hy, rfl⟩
    have hyH : ((y : smD ε (rreg ε)) : L2 ε) ∈ Hlam ε Ψ v₀ :=
      Submodule.le_topologicalClosure _ ⟨y, hy, rfl⟩
    have := hz _ (sigLam_smooth_of_genSub hyH)
    rwa [Submodule.coe_inner] at this
  have hzc : (z : L2 ε) ∈ closure (((genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)).map (smD ε (rreg ε)).subtype :
      Submodule ℂ (L2 ε)) : Set (L2 ε)) := by
    have := z.2
    unfold Hlam closGen at this
    rwa [← Submodule.topologicalClosure_coe]
  have h0 : inner ℂ (z : L2 ε) (z : L2 ε) = (0 : ℂ) := hcl.closure_subset_iff.2 hsub hzc
  exact Subtype.ext (inner_self_eq_zero.1 h0)
end ReciprocityTheory.ChartRestriction.DS.DecInf
