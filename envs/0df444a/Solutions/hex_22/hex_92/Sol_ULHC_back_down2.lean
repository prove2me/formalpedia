-- Prove2me | solution 1 for ULHC.back_down2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T06:19:33.605479+00:00
-- url     : https://prove2.me/submissions/e9ec6f33-7f2e-4451-80e5-a055853d39c0

import Definitions.hex_b7.hex_d1.Def_ULHC_Enum
import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Definitions.hex_6a.hex_93.Def_ULHC_Created
import Definitions.hex_ff.hex_4b.Def_ULHC_Near
import Theorems.hex_00.hex_0e.Thm_ULHC_deg_back2
import Theorems.hex_df.hex_d0.Thm_ULHC_corners4
import Theorems.hex_d0.hex_c9.Thm_ULHC_ind_of_mem
import Theorems.hex_4f.hex_80.Thm_ULHC_ind_of_not_mem
import Theorems.hex_fe.hex_bc.Thm_ULHC_back_outer2_light
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_0c.hex_33.Thm_ULHC_cellJ_zero


set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {F : Finset Edge} (hF : Deg2 V F) {c : Pt} {s : Side} {n : ℕ}
include hF
variable (hT : NoTypeIII V F)
include hT
namespace ULHC
theorem _root_.solution (hp : StripPat F c s n) (hn : 2 ≤ n) (hc : IsCell V c)
    (hsep : ¬ Conn F (back1 c s) (front1 c s)) : lat2 (nb c s.opp) s ∈ F := by
  have hbo := back_outer2_light hF hT hp hn hc hsep
  obtain ⟨hbk, hl, _⟩ := hp
  have h0 := hl 0 (by omega)
  rw [cellJ_zero] at h0
  have hl0 : lat2 c s ∉ F := fun h => by have := h0.2.1 h; omega
  have hd := hF.2 _ (corners4 hc s).2.1
  rw [deg_back2, ind_of_not_mem hl0, ind_of_mem hbk, ind_of_not_mem hbo] at hd
  by_contra hx
  rw [ind_of_not_mem hx] at hd
  omega
end ULHC
