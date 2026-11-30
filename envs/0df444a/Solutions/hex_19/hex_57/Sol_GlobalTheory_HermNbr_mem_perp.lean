-- Prove2me | solution 1 for GlobalTheory.HermNbr.mem_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:00:54.466137+00:00
-- url     : https://prove2.me/submissions/f59f6b9a-accb-4560-96f1-e46469a08381

import Mathlib
import Definitions.hex_d3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HfAlgSmulRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}
open scoped BigOperators
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}
namespace GlobalTheory.HermNbr
namespace _root_.GlobalTheory.HermNbr
theorem _root_.solution {cK : K ≃+* K} {J : Matrix (Fin r) (Fin r) K}
    {L : Submodule O (Fin r → K)}
    {v x : Fin r → K} : x ∈ _root_.GlobalTheory.HermNbr.perp cK J L v ↔
      x ∈ L ∧ _root_.GlobalTheory.HermNbr.hf cK J v x ∈ (algebraMap O K).range :=
  Iff.rfl
end _root_.GlobalTheory.HermNbr
end GlobalTheory.HermNbr
