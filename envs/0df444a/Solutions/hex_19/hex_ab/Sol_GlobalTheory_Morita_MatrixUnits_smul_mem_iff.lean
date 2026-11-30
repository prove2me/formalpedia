-- Prove2me | solution 1 for GlobalTheory.Morita.MatrixUnits.smul_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:04:09.107881+00:00
-- url     : https://prove2.me/submissions/0a40322b-401a-4fa2-936d-ad13a7e7fee8

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
namespace GlobalTheory.Morita.MatrixUnits
theorem _root_.solution {L L' : Submodule R N} (hL : U.IsStable L) (hL' : U.IsStable L') (a : ι) (r : R) :
    (∀ x ∈ L, r • x ∈ L') ↔ ∀ y ∈ U.cornerPart a L, r • y ∈ U.cornerPart a L' := by
  constructor
  · intro h y hy; exact h _ hy
  · intro h x hx
    refine U.mem_of_forall hL' a fun i => ?_
    rw [map_smul]
    exact h ⟨U.E a i x, U.apply_mem_corner a i x⟩ (hL a i x hx)
end GlobalTheory.Morita.MatrixUnits
