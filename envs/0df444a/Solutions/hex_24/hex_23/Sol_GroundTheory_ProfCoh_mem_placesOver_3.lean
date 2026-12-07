-- Prove2me | solution 3 for GroundTheory.ProfCoh.mem_placesOver
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:19.791282+00:00
-- url     : https://prove2.me/submissions/1ebf8138-add1-4e9d-b5f7-1a9d1983bb1c

import Mathlib
import Definitions.hex_fd.hex_c3.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_MaxUnramifiedOutside
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain
variable {F : Type*} [Field F]
variable {L : Type*} [Field L] [Algebra F L]
theorem solution {S : Set (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 L)} :
    w ∈ placesOver S ↔ ∃ v ∈ S, w.asIdeal.LiesOver v.asIdeal := by 
  exact Iff.rfl
