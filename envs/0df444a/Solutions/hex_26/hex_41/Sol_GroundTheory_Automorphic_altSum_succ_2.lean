-- Prove2me | solution 2 for GroundTheory.Automorphic.altSum_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:20:03.94548+00:00
-- url     : https://prove2.me/submissions/a57722fa-5130-4f3a-9a4c-6085abca90dc

import Mathlib
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GroundTheory GroundTheory.Automorphic
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
theorem solution (k : ℕ) (h : V → W) (y : Fin (k + 1) → V) (s : V) :
    altSum (k + 1) h y s = altSum k (fun t => h (t + y 0) - h t) (Fin.tail y) s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
