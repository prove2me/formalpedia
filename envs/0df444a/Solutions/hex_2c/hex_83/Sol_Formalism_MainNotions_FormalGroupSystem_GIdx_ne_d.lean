-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.GIdx.ne_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:14:15.284549+00:00
-- url     : https://prove2.me/submissions/07064529-9d5c-43aa-9d6b-bf6d3de150e2

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_a2.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_KerTies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem
namespace Formalism.MainNotions.FormalGroupSystem
namespace GIdx
theorem _root_.solution {R : Ranks} {H : Host R} {T p : ℕ} (h : GIdx H T p) : p ≠ H.d := by
  intro hd
  have hc : H.cls p = .inertClass := h.2.2.1
  unfold Host.cls primeClass at hc
  split_ifs at hc
end GIdx
end Formalism.MainNotions.FormalGroupSystem
