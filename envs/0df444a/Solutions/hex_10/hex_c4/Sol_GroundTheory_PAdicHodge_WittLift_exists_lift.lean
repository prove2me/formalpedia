-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittLift.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:19:05.889071+00:00
-- url     : https://prove2.me/submissions/f9dbb9b9-a64f-4922-9528-8b81dd826492

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [CommRing k] [CharP k p] {ι : Type*} [Fintype ι]
variable {e : ℕ}
variable [PerfectRing k p]
omit [CharP k p] [Fintype ι] [PerfectRing k p]
namespace GroundTheory.PAdicHodge.WittLift
theorem _root_.solution (x : ι → k) : ∃ y : ι → 𝕎 k, red y = x :=
  ⟨fun i => teichmuller p (x i), funext fun _ => rfl⟩
end GroundTheory.PAdicHodge.WittLift
