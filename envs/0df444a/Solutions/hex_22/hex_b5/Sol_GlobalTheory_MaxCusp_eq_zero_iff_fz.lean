-- Prove2me | solution 1 for GlobalTheory.MaxCusp.eq_zero_iff_fz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:58.592381+00:00
-- url     : https://prove2.me/submissions/614a90c3-7275-4ae6-ace4-e826a45a388e

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Theorems.hex_c0.hex_aa.Thm_GlobalTheory_MaxCusp_exists_fz_eq
import Theorems.hex_75.hex_78.Thm_GlobalTheory_MaxCusp_orb_periodic
import Theorems.hex_29.hex_f7.Thm_GlobalTheory_MaxCusp_continuous_orb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_MaxCusp_Zb_dom
import Theorems.hex_ed.hex_40.Thm_GlobalTheory_MaxCusp_Zb_zero
import Theorems.hex_4f.hex_54.Thm_GlobalTheory_MaxCusp_exists_form_eq
import Theorems.hex_e0.hex_c6.Thm_GlobalTheory_MaxCusp_isFreqZ_iff
import Theorems.hex_24.hex_7d.Thm_GlobalTheory_TorusFourier_coeff_eq_cubeCoeff
import Theorems.hex_0f.hex_b2.Thm_GlobalTheory_TorusFourier_eq_zero_iff
import Theorems.hex_d7.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_Zb_dom
import Theorems.hex_d7.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientMatrices_Zb_zero
import Theorems.hex_0f.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCubeVolume_Zb_dom
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution {u : Fin d → Fin r → E} (hu : ∀ i k, herm X.Gm (u i) (u k) = 0) {g : ℕ}
    (hg : 0 < g) {G : Frame X.Ψ r → ℂ} (hc : ContinuousOn G X.dom)
    (hG : ∀ b ∈ LZ X d g, ∀ x ∈ X.dom, G (Zb X u b x) = G x) :
    (∀ x ∈ X.dom, G x = 0) ↔
      ∀ χ, IsHerm χ → IsFreqZ X g χ → ∀ x ∈ X.dom, fz X u g χ G x = 0 := by
  obtain ⟨e, he, hfz⟩ := exists_fz_eq (d := d) X hg
  constructor
  · intro h χ h1 h2 x hx
    have : orb X u G x = 0 := funext fun b => h _ (Zb_dom X u hu _ b.2 hx)
    simp [hfz u χ h1 h2, this, cubeCoeff]
  · intro h x hx
    have hD := ZSpan.isAddFundamentalDomain e (Measure.addHaar : Measure (hermSub X.Ψ d))
    have hp := orb_periodic X hu hG hx
    rw [← he] at hp
    have := (eq_zero_iff _ hD (continuous_orb X hu hc hx) hp).2 fun φ hφ => by
      obtain ⟨χ, h1, rfl⟩ := exists_form_eq X φ
      have h2 := (isFreqZ_iff X χ).2 (he ▸ hφ)
      rw [coeff_eq_cubeCoeff e hD hp hφ, ← hfz u χ h1 h2, h χ h1 h2 x hx]
    have h0 := congrFun this 0
    rwa [orb, Submodule.coe_zero, Zb_zero] at h0
end GlobalTheory.MaxCusp
