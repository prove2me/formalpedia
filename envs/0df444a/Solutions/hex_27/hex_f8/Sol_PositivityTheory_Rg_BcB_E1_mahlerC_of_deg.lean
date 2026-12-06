-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E1.mahlerC_of_deg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:31:36.544888+00:00
-- url     : https://prove2.me/submissions/b2e25b02-ea3a-4864-9181-f89b0eef60cd

import Definitions.hex_ca.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ContinuousPA
import Definitions.hex_77.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_Mahler
import Theorems.hex_b4.hex_e6.Thm_P2M_PositivityTheory_Rg_BcB_E1_cutBox_of__af6847a027cd
import Theorems.hex_5b.hex_66.Thm_PositivityTheory_Rg_BcB_E1_cellCover_holds
import Theorems.hex_51.hex_12.Thm_PositivityTheory_Rg_BcB_E1_finrank_img
import Theorems.hex_0c.hex_20.Thm_PositivityTheory_Rg_BcB_E1_img_img_inv
import Theorems.hex_7c.hex_9f.Thm_PositivityTheory_Rg_BcB_E1_img_top
import Theorems.hex_7f.hex_1c.Thm_PositivityTheory_Rg_Rs_JSqIntGlue_continuous_tor
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
open PositivityTheory.Rg.Rs GlobalTheory.CuspRep
theorem solution (h1 : DegBasis) (h2 : DegAdelic) (h3 : DegBdd) (h4 : DegRat) : D1.MahlerC := by
  intro E _ _ _ n c
  obtain ⟨Ω₀, hΩ, hc⟩ := cellCover_holds E n
  obtain ⟨C, -, hC⟩ := cutBox_of' h1 h2 h3 E n Ω₀ hΩ
  refine ⟨(fun p : (Fin n → ℝ) × GA E n => An.tor E p.1 * p.2) '' (Metric.closedBall 0 (C * (1 + |c|)) ×ˢ Ω₀),
    ((isCompact_closedBall _ _).prod hΩ).image ((JSqIntGlue.continuous_tor.comp continuous_fst).mul continuous_snd),
    fun g a1 a2 => ?_⟩
  obtain ⟨γ, m, o, ho, e⟩ := hc g
  refine ⟨ratGL E n γ⁻¹, ⟨_, rfl⟩, _, ⟨(_, o), ⟨mem_closedBall_zero_iff.2
    (hC (fun i => (m i : ℝ)) o ho _ (abs_nonneg c) (fun W hW => ?_) ?_), ho⟩, rfl⟩, ?_⟩
  · rw [← e, ← img_img_inv γ W, h4]
    exact (a1 _ (by rw [finrank_img, hW])).trans (le_abs_self c)
  · rw [← e, ← img_top γ, h4]
    linarith [le_abs_self c, (abs_le.1 a2).1]
  · simp only [← e, map_inv, inv_mul_cancel_left]
