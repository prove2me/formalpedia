-- Prove2me | solution 1 for GroundTheory.Global.differentiableAt_continuedDedekindZeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:11:19.325396+00:00
-- url     : https://prove2.me/submissions/4029c311-d5bd-44b3-a7c9-b8abaddf5c10

import Mathlib
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Theorems.hex_56.hex_1c.Thm_GroundTheory_Global_differentiableOn_continuedDedekindZeta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped Real
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open HeckeCharacter
namespace GroundTheory.Global
theorem _root_.solution {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (continuedDedekindZeta K) s :=
  (differentiableOn_continuedDedekindZeta K).differentiableAt (isOpen_compl_singleton.mem_nhds hs)
end GroundTheory.Global
