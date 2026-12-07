-- Prove2me | solution 2 for GlobalTheory.Core.Rk.dualH_muMax
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:50:43.519577+00:00
-- url     : https://prove2.me/submissions/93cd3a21-da31-48c4-b6e9-4129a662e15c

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module
theorem solution {K : Type} [Field K] [NumberField K] [StarRing K] (A : HLat K) : (dualH A).muMax = A.muMaxDual := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
