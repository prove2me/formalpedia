-- Prove2me | solution 1 for GlobalTheory.GeoGraft.Keeps.symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:07:30.240806+00:00
-- url     : https://prove2.me/submissions/86715c80-bc57-4938-a291-0638912ab61a

import Mathlib
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeoTiedPGraft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo NumberField
open GlobalTheory GlobalTheory.GeoGraft
variable {D : D7}
namespace GlobalTheory.GeoGraft
namespace Keeps
theorem _root_.solution {X Y : DivX D} (h : Keeps X Y) : Keeps Y X := by
  obtain ⟨Yg, i', hi', rfl⟩ := h
  exact ⟨Y, Y.iMj, Y.iMj_mem, rfl⟩
end Keeps
end GlobalTheory.GeoGraft
