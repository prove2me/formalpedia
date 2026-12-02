-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.dl_of_chosen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:17:39.419916+00:00
-- url     : https://prove2.me/submissions/c6e7d2b1-2fd9-4067-af84-9c13bd6d9c86

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Theorems.hex_9a.hex_3a.Thm_Formalism_MainNotions_Lnk_ev_le_rpow
import Theorems.hex_90.hex_c0.Thm_Formalism_MainNotions_Lnk_dl_at_of
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_72.hex_7d.Thm_Formalism_MainNotions_Lnk_fam_eps_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C5 : ℝ) (h : ChosenQD Fm C5) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps := by
  have heps : 0 < eps := fam_eps_pos Fm
  obtain ⟨a0, h⟩ := h
  obtain ⟨a1, ha1, h1⟩ := ev_le_rpow (eps / 2) (by positivity) (max C5 0 * (2 / eps))
  refine ⟨max (max a0 a1) (Fm.x1 + 1), fun x hx i => ?_⟩
  have e0 : x ≥ a0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have e1 : x ≥ a1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have e2 : Fm.x1 < x := by have := le_trans (le_max_right (max a0 a1) (Fm.x1 + 1)) hx; linarith
  have hx1 : 1 ≤ x := le_trans ha1 e1
  have hx0 : 0 < x := by linarith
  rw [Fm.L_x x i e2, Fm.L_eps x i]
  have hd := dl_at_of (Fm.L x i) x eps C5 (h x e0 i)
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog : Real.log x ≤ x ^ (eps / 2) / (eps / 2) := Real.log_le_rpow_div hx0.le (by positivity)
  have hp : 0 < x ^ (eps / 2) := Real.rpow_pos_of_pos hx0 _
  have hsplit : x ^ eps = x ^ (eps / 2) * x ^ (eps / 2) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  calc |(Fm.L x i).logDerivativeAtOne| ≤ C5 * Real.log x := hd
    _ ≤ max C5 0 * Real.log x := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0
    _ ≤ max C5 0 * (x ^ (eps / 2) / (eps / 2)) := mul_le_mul_of_nonneg_left hlog (le_max_right _ _)
    _ = (max C5 0 * (2 / eps)) * x ^ (eps / 2) := by field_simp
    _ ≤ x ^ (eps / 2) * x ^ (eps / 2) := mul_le_mul_of_nonneg_right (h1 x e1) hp.le
    _ = x ^ eps := hsplit.symm
end Formalism.MainNotions.Lnk
