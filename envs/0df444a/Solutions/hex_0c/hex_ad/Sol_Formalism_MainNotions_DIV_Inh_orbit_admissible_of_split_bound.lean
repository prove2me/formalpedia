-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.orbit_admissible_of_split_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:37:28.639329+00:00
-- url     : https://prove2.me/submissions/2f74b78d-7f48-414f-adcb-b0f523c1f5ab

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
import Theorems.hex_f8.hex_63.Thm_Formalism_MainNotions_DIV_Inh_five_le_of_class
import Theorems.hex_db.hex_4d.Thm_Formalism_MainNotions_DIV_Inh_orbOK_of_class

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (h3 : 3 ≤ D.host.splitBound) : OrbitParityCond D := by
  unfold OrbitParityCond
  exact ⟨fun p hp hc => orbOK_of_class D p hp h3 hc, fun p hp hc => five_le_of_class D p hp h3 (Or.inl hc)⟩
end Formalism.MainNotions.DIV.Inh
