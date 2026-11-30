-- Prove2me | solution 1 for ULHC.perp_bf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:40:42.351458+00:00
-- url     : https://prove2.me/submissions/a8e3473f-1251-42a0-ac97-2787cee60c64

import Definitions.hex_ff.hex_4b.Def_ULHC_Near
import Definitions.hex_b2.hex_ee.Def_ULHC_Touch
import Theorems.hex_92.hex_29.Thm_ULHC_Adj_symm
import Theorems.hex_a9.hex_3d.Thm_ULHC_Conn_symm
import Theorems.hex_3f.hex_d8.Thm_ULHC_Conn_trans
import Theorems.hex_6a.hex_01.Thm_ULHC_DWalk_trans
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_bb.hex_4f.Thm_ULHC_PStep_symm


set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution {F : Finset Edge} {d : Pt} {s tf : Side} {P : Prop} (g1 : lat1 d tf ∈ F ↔ P)
    (g2 : lat2 d tf ∈ F ↔ P)
    (fl : (lat1 d tf = back d s ∧ lat2 d tf = front d s) ∨ (lat1 d tf = front d s ∧ lat2 d tf = back d s)) :
    back d s ∈ F ↔ front d s ∈ F := by
  rcases fl with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at g1; rw [h2] at g2; exact g1.trans g2.symm
  · rw [h1] at g1; rw [h2] at g2; exact g2.trans g1.symm
end ULHC
