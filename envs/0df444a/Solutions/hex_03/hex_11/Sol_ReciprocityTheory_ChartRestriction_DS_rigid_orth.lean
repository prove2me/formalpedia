-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.rigid_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:40:31.801953+00:00
-- url     : https://prove2.me/submissions/11a8089e-b210-419f-883a-c29eef67bd61

import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_b6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_RorthFunctionalEqZero
import Definitions.hex_4b.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_RigidOrth
import Theorems.hex_97.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_closure_mapsTo_of_genSub
import Theorems.hex_7e.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_exists_exp_eq_of_mem_Kset
import Theorems.hex_8d.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_exp_apply_mem_topologicalClosure
import Theorems.hex_03.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_exp_inK_apply_mem_closure
import Theorems.hex_15.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_polar_UJ
import Theorems.hex_7f.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_rigid_orth_closure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ε : Fin n → Bool} {lam : Fin n → ℝ} (hgap : StdGap ε lam)
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ)
    {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D} (hD : IsDerivedOn ε σ D E)
    {V : Submodule ℂ D} (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v)
    (j' : V →ₗ[ℂ] H) (hj : ∀ k ∈ Kset ε, ∀ v w : V, ((w : D) : H) = σ k ((v : D) : H) → j' w = σ k (j' v))
    (horth : ∀ v v' : V, inner ℂ (j' v') ((v : D) : H) = 0) :
    ∀ g ∈ UJset ε, ∀ v v' : V, inner ℂ (j' v') (σ g ((v : D) : H)) = 0 := by
  intro g hg v v'
  have hC := rigid_orth_closure hgap hσ hD hV hc hVK j' hj horth v'
  apply hC
  obtain ⟨k, hk, Y, hY, rfl⟩ := polar_UJ hg
  have hVf : FiniteDimensional ℂ V := hV.1
  have hVK' : IsKStableSub ε E V := hV.2.1
  have hv : (v : D) ∈ genSub E V := by
    unfold genSub
    exact Submodule.mem_sInf.mpr fun T hT => hT.1 v.2
  have hkJ : kᴴ * Jm ε * k = Jm ε := by
    obtain ⟨hku, hkJ⟩ := hk
    have hu : kᴴ * k = 1 := (Matrix.mem_unitaryGroup_iff').mp hku
    rw [Matrix.mul_assoc, ← hkJ, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hkU : k ∈ UJset ε := hkJ
  have heU : NormedSpace.exp Y ∈ UJset ε := by
    have hg' : (k * NormedSpace.exp Y)ᴴ * Jm ε * (k * NormedSpace.exp Y) = Jm ε := hg
    rw [Matrix.conjTranspose_mul] at hg'
    show (NormedSpace.exp Y)ᴴ * Jm ε * NormedSpace.exp Y = Jm ε
    calc (NormedSpace.exp Y)ᴴ * Jm ε * NormedSpace.exp Y
        = (NormedSpace.exp Y)ᴴ * (kᴴ * Jm ε * k) * NormedSpace.exp Y := by rw [hkJ]
      _ = ((NormedSpace.exp Y)ᴴ * kᴴ) * Jm ε * (k * NormedSpace.exp Y) := by
          simp only [Matrix.mul_assoc]
      _ = Jm ε := hg'
  rw [hσ.1.2 k hkU _ heU, ContinuousLinearMap.comp_apply]
  have h1 := exp_apply_mem_topologicalClosure hσ hD hVf hVK' hc hY hv
  obtain ⟨Z, hZ, hZk⟩ := exists_exp_eq_of_mem_Kset hk
  refine closure_mapsTo_of_genSub (σ k) (fun w hw => ?_) h1
  rw [← hZk]
  exact exp_inK_apply_mem_closure hσ hD hVf hVK' hZ hw
end ReciprocityTheory.ChartRestriction.DS
