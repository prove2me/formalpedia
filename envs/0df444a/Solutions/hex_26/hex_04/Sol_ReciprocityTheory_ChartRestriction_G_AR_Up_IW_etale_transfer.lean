-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.etale_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:48:35.286632+00:00
-- url     : https://prove2.me/submissions/9175ecbe-b690-4c7c-822e-7b06e8a42ce2

import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
import Theorems.hex_a0.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_diff
import Theorems.hex_af.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_sig_lact
import Theorems.hex_c4.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_sig_rmul
import Theorems.hex_93.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_lact_rmul_diff
import Theorems.hex_99.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_isOpen_dom
import Theorems.hex_f2.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_sig_cpt_diffAt
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ContDiff Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
theorem _root_.solution (hLU : LUStatement (E := E)) {L : Wt X.Ψ r} {w0 : Frame X.Ψ r → ℂ}
    {s : Fin (nd X) → Frame X.Ψ r → ℂ} (hw0 : X.IsSec L w0) (hs : ∀ k, X.IsSec L (s k))
    {xa : Frame X.Ψ r} (hxa : xa ∈ X.dom)
    (hdet : (fderiv ℂ (fun z => sig X w0 s (cpt X xa z)) 0).det ≠ 0)
    {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r)
    {x1 : Frame X.Ψ r} (ho1 : IsOrth X x1) {b1 : Frame X.Ψ r} (hb1 : b1 ∈ Bor X.Ψ r)
    (hy : lact γ (rmul xa b) = rmul x1 b1) (hw1 : w0 x1 ≠ 0) :
    (fderiv ℂ (fun z => sig X w0 s (cpt X x1 z)) 0).det ≠ 0 := by
  obtain ⟨Δ, zOf, bOf, hΔd, -, hzOf, -, hdec, hlast⟩ := hLU r X x1 ho1
  set Y : V (nd X) → Frame X.Ψ r := fun z => lact γ (rmul (cpt X xa z) b) with hYdef
  have hYd : Differentiable ℂ Y := lact_rmul_diff X (cpt_diff X xa) γ b
  have hY0 : Y 0 = rmul (cpt X x1 0) b1 := by
    simp only [hYdef, cpt_zero]
    exact hy
  obtain ⟨hΔ0, hz0, -⟩ := hlast 0 (zero_mem_OmF X x1 ho1) b1 hb1
  rw [← hY0] at hΔ0 hz0
  set G := {x : Frame X.Ψ r | x ∈ X.dom ∧ Δ x ≠ 0} with hGdef
  have hGo : IsOpen G :=
    hΔd.continuous.continuousOn.isOpen_inter_preimage (isOpen_dom X) isOpen_compl_singleton
  have hY0G : Y 0 ∈ G := ⟨by rw [hY0, cpt_zero]; exact OntoS.dom_rmul X (orth_mem_dom X x1 ho1) hb1, hΔ0⟩
  have e1 : ∀ᶠ z in 𝓝 (0 : V (nd X)), Y z ∈ G :=
    hYd.continuous.continuousAt.preimage_mem_nhds (hGo.mem_nhds hY0G)
  have e2 : ∀ᶠ z in 𝓝 (0 : V (nd X)), cpt X xa z ∈ X.dom :=
    (cpt_diff X xa).continuous.continuousAt.preimage_mem_nhds
      ((isOpen_dom X).mem_nhds (by rw [cpt_zero]; exact hxa))
  have hev : ∀ᶠ z in 𝓝 (0 : V (nd X)), Y z ∈ G ∧ cpt X xa z ∈ X.dom := e1.and e2
  set Λ : V (nd X) → V (nd X) := fun z => zOf (Y z) with hΛdef
  have hΛ0 : Λ 0 = 0 := hz0
  have hΛd : DifferentiableAt ℂ Λ 0 :=
    ((hzOf (Y 0) hY0G).differentiableAt (hGo.mem_nhds hY0G)).comp 0 (hYd 0)
  have hrel : (fun z => sig X w0 s (cpt X xa z)) =ᶠ[𝓝 0]
      (fun w => sig X w0 s (cpt X x1 w)) ∘ Λ := by
    filter_upwards [hev] with z hz
    obtain ⟨⟨hYdom, hΔz⟩, hcz⟩ := hz
    obtain ⟨hzO, hbO, hdecz⟩ := hdec (Y z) hYdom hΔz
    calc sig X w0 s (cpt X xa z) = sig X w0 s (rmul (cpt X xa z) b) :=
          (sig_rmul X hw0 hs hb hcz).symm
      _ = sig X w0 s (Y z) := (sig_lact X hw0 hs hγ (OntoS.dom_rmul X hcz hb)).symm
      _ = sig X w0 s (rmul (cpt X x1 (Λ z)) (bOf (Y z))) := by rw [← hdecz]
      _ = sig X w0 s (cpt X x1 (Λ z)) := sig_rmul X hw0 hs hbO hzO
  have hσ1 : DifferentiableAt ℂ (fun w => sig X w0 s (cpt X x1 w)) (Λ 0) := by
    rw [hΛ0]
    refine sig_cpt_diffAt X hw0 hs ?_ ?_
    · rw [cpt_zero]; exact orth_mem_dom X x1 ho1
    · rw [cpt_zero]; exact hw1
  have hfd : fderiv ℂ (fun z => sig X w0 s (cpt X xa z)) 0 =
      (fderiv ℂ (fun w => sig X w0 s (cpt X x1 w)) 0).comp (fderiv ℂ Λ 0) := by
    rw [hrel.fderiv_eq, fderiv_comp 0 hσ1 hΛd, hΛ0]
  rw [hfd] at hdet
  intro h1
  apply hdet
  show LinearMap.det (((fderiv ℂ (fun w => sig X w0 s (cpt X x1 w)) 0 : V (nd X) →L[ℂ] V (nd X)) :
    V (nd X) →ₗ[ℂ] V (nd X)) ∘ₗ ((fderiv ℂ Λ 0 : V (nd X) →L[ℂ] V (nd X)) : V (nd X) →ₗ[ℂ] V (nd X))) = 0
  rw [LinearMap.det_comp]
  have h1' : LinearMap.det ((fderiv ℂ (fun w => sig X w0 s (cpt X x1 w)) 0 : V (nd X) →L[ℂ] V (nd X)) :
    V (nd X) →ₗ[ℂ] V (nd X)) = 0 := h1
  rw [h1', zero_mul]
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
