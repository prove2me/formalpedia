-- Prove2me | solution 1 for reflect_image_Ioo_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:40:37.260634+00:00
-- url     : https://prove2.me/submissions/7f4c9edf-6fc9-49e2-8b66-4fd3b59db8eb

import Mathlib
import Definitions.hex_6a.hex_48.Def_OneMfld_UnitInterval
import Definitions.hex_38.hex_2c.Def_OneMfld_GlueBlocks

set_option autoImplicit true
open Set Topology
noncomputable section
theorem _root_.solution {p : NNReal} (_hp : p < 1) :
    (fun y : NNReal => 1 - y) '' Ioo p 1 = Ioo 0 (1 - p) := by
  ext z
  constructor
  · rintro ⟨y, ⟨hyp, hy1⟩, rfl⟩
    exact ⟨tsub_pos_of_lt hy1, tsub_lt_tsub_left_of_le hy1.le hyp⟩
  · rintro ⟨hz0, hzp⟩
    have hz1 : z ≤ 1 := (hzp.trans_le tsub_le_self).le
    exact ⟨1 - z, ⟨lt_tsub_comm.mp hzp, tsub_lt_self one_pos hz0⟩,
      tsub_tsub_cancel_of_le hz1⟩
