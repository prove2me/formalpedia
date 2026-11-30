-- Prove2me | solution 1 for OChart.connected_source
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:39:08.902384+00:00
-- url     : https://prove2.me/submissions/db264380-5033-4e62-b9d1-39bfb2aa9587

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts
import Theorems.hex_c0.hex_a6.Thm_chart_target_nonempty
import Theorems.hex_4f.hex_6b.Thm_partial_homeo_source_connected_iff_target_connected


set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]
namespace OChart
theorem _root_.solution (a : OChart M) (h : a.source.Nonempty) :
    IsConnected a.source := by
  apply (partial_homeo_source_connected_iff_target_connected a.toOpenPartialHomeomorph).mpr
  obtain ⟨x, y, hxy⟩ := a.target_ioo
  have hne : a.target.Nonempty := chart_target_nonempty _ h
  rw [←hxy] at hne ⊢
  exact isConnected_Ioo (Set.nonempty_Ioo.mp hne)
end OChart
