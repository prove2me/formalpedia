-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coefE_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:58:36.586053+00:00
-- url     : https://prove2.me/submissions/3d39fe08-eef3-4450-90ba-80a7bd3b91a1

import Definitions.hex_d7.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefDTensActPow
import Definitions.hex_c1.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefETensGrpMul
import Theorems.hex_17.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_coefE_tensGrp_one
import Theorems.hex_6a.hex_1b.Thm_ReciprocityTheory_ChartRestriction_DS_coefE_goodP
import Theorems.hex_3d.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_coefE_goodK
import Theorems.hex_21.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_coefE_one_mem
import Theorems.hex_4e.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_coefE_line
import Theorems.hex_7e.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_exists_exp_eq_of_mem_Kset
import Theorems.hex_15.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_polar_UJ
import Theorems.hex_aa.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_rq_K_UJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (dual : Bool) (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {V V' : Submodule ℂ D} (hVf : FiniteDimensional ℂ V) (hVK : IsKStableSub ε E V) {c : ℝ}
    (hc : ∀ v ∈ V, casimir E v = (c : ℂ) • v) (hV'f : FiniteDimensional ℂ V')
    (hV'K : IsKStableSub ε E V') {c' : ℝ} (hc' : ∀ v ∈ V', casimir E v = (c' : ℂ) • v)
    {ι : D →ₗ[ℂ] (Fin n → D)}
    (hι1 : ∀ x ∈ genSub E V', ι x ∈ tensSub (genSub E V))
    (hιE : ∀ a b, ∀ x ∈ genSub E V', ι (E a b x) = tensF dual E a b (ι x))
    (f : Fin n → D) (z : D)
    (hz : ∀ y ∈ genSub E V', inner ℂ z y = ∑ c, inner ℂ (f c) (ι y c)) :
    ∀ g ∈ UJset ε, CoefQ dual σ E V' ι f z g := by
  intro g hg
  obtain ⟨k, hk, Y, hY, rfl⟩ := polar_UJ hg
  obtain ⟨Z, hZ, rfl⟩ := exists_exp_eq_of_mem_Kset hk

  have hQ1 : CoefQ dual σ E V' ι f z 1 := by
    intro y hy
    rw [coefE_tensGrp_one dual hσ, hσ.1.1, ContinuousLinearMap.one_apply]
    simp only [← Submodule.coe_inner]
    exact (hz y hy).symm

  have hZ1 := coefE_line dual hσ hD hZ.1 one_pos (coefE_goodK hD hVf hVK hZ 1)
    (coefE_goodK hD hV'f hV'K hZ 1) hι1 hιE f z coefE_one_mem hQ1 1
  simp only [one_mul, Complex.ofReal_one, one_smul] at hZ1

  have hr : 0 < 1 / (√2 * √(∑ a, ∑ b, ‖Y a b‖ ^ 2) + 1) := by positivity
  have hY1 := coefE_line dual hσ hD hY.1 hr (coefE_goodP hσ hD hVf hVK hc hY)
    (coefE_goodP hσ hD hV'f hV'K hc' hY) hι1 hιE f z (rq_K_UJ hk) hZ1 1
  simpa using hY1
end ReciprocityTheory.ChartRestriction.DS
