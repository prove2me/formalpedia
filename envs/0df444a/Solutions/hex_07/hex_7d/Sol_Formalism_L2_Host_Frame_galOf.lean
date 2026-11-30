-- Prove2me | solution 1 for Formalism.L2.Host.Frame.galOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:41:31.41482+00:00
-- url     : https://prove2.me/submissions/21a2a937-31a9-4b7c-9142-c0bf1dfa7d31

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.L2.Host.Frame
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
namespace Formalism.L2.Host.Frame
theorem _root_.solution : T.j.fieldRange.fixingSubgroup = GalOf (H.EQ) := by
  rw [T.range]
end Formalism.L2.Host.Frame
