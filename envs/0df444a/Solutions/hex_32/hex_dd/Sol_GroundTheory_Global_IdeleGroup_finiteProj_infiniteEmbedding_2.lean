-- Prove2me | solution 2 for GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:39.213353+00:00
-- url     : https://prove2.me/submissions/1bd17015-73d0-4585-a39a-18d6611df82d

import Mathlib
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.IdeleGroup
theorem solution (v : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K)
    (x : (w.Completion)ˣ) : finiteProj v (infiniteEmbedding w x) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
