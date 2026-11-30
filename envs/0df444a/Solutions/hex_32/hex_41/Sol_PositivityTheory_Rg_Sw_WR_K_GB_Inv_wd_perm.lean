-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.WR.K.GB.Inv.wd_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:45:08.637536+00:00
-- url     : https://prove2.me/submissions/ce52694c-43d8-4e2f-adf1-9a973838163a

import Definitions.hex_3f.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsGainBSt
import Definitions.hex_92.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_GBInvar
import Theorems.hex_78.hex_0c.Thm_PositivityTheory_Rg_Sw_WR_K_GB_Inv_wd_smooth
import Theorems.hex_8f.hex_ed.Thm_PositivityTheory_Rg_Sw_WR_K_GB_Inv_dd_congr
import Theorems.hex_4a.hex_71.Thm_PositivityTheory_Rg_Sw_WR_K_GB_Inv_dd_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.K PositivityTheory.Rg.Sw.WR.K.GB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open PositivityTheory.Rg.Sw.WR.K.GB.Inv
namespace PositivityTheory.Rg.Sw.WR.K.GB.Inv
theorem _root_.solution {F : Mc n → ℂ} {U : Set (Mc n)} (hU : IsOpen U) (hF : ContDiffOn ℂ (⊤ : ℕ∞) F U)
    {L L' : List (Mc n)} (h : L.Perm L') : ∀ x ∈ U, wd L F x = wd L' F x := by
  induction h with
  | nil => intro x _; rfl
  | cons a _ ih => intro x hx; exact dd_congr hU ih a hx
  | swap a b l => intro x hx; exact dd_swap hU (wd_smooth hU hF l) a b hx
  | trans _ _ ih1 ih2 => intro x hx; rw [ih1 x hx, ih2 x hx]
end PositivityTheory.Rg.Sw.WR.K.GB.Inv
