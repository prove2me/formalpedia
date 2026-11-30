-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.mul_pow_eq_of_invSelf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:37:33.54375+00:00
-- url     : https://prove2.me/submissions/1177d0f1-6c2c-447a-8cb7-d1f78cd66b1c

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Theorems.hex_d3.hex_f8.Thm_GroundTheory_PAdicHodge_TeichLift_invSelf_pow_mul_pow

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : Γ} (N : ℕ) :
    (algebraMap Γ T.B x * IsLocalization.Away.invSelf T.π ^ N) * algebraMap Γ T.B T.π ^ N =
      algebraMap Γ T.B x := by
  rw [mul_assoc, T.invSelf_pow_mul_pow, mul_one]
end GroundTheory.PAdicHodge.TeichLift
