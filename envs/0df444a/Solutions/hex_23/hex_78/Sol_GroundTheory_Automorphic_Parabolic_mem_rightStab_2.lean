-- Prove2me | solution 2 for GroundTheory.Automorphic.Parabolic.mem_rightStab
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:18.931584+00:00
-- url     : https://prove2.me/submissions/a57fdc4e-5f10-49d2-bec7-bff1bf08b67e

import Mathlib
import Definitions.hex_1c.hex_4e.Def_GroundTheory_AutomorphicForms_GeometricLemmaAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Set
variable {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]
omit [AddCommGroup W] [Module ℂ W]
theorem solution {f : G → W} {g : G} : g ∈ rightStab f ↔ ∀ x, f (x * g) = f x := by 
  exact Iff.rfl
