-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.HasBasisAway.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:28:07.659486+00:00
-- url     : https://prove2.me/submissions/be180860-3852-4e27-bf4c-dcba96f99449

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_7d.hex_08.Thm_GlobalTheory_GenericFreeness_IsBasisAway_union

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {X : Type*} [AddCommGroup X] [Module R X]
namespace GlobalTheory.GenericFreeness
namespace HasBasisAway
theorem _root_.solution {a : R} {P Q U : Submodule R M} (hPQ : P ≤ Q)
    (hQU : Q ≤ U) (hs : HasBasisAway a P Q) (ht : HasBasisAway a Q U) :
    HasBasisAway a P U := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, ht⟩ := ht
  exact ⟨_, hs.union hPQ hQU ht⟩
end HasBasisAway
end GlobalTheory.GenericFreeness
