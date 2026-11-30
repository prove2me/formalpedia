-- Prove2me | solution 1 for GroundTheory.PAdicHodge.tateTraceHat_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T05:28:45.731161+00:00
-- url     : https://prove2.me/submissions/2fef1808-77dd-4f2c-9885-028c2816ec5e

import Mathlib
import Definitions.hex_a3.hex_23.Def_GroundTheory_PAdicHodge_NormalizedTraceTower
import Definitions.hex_a6.hex_44.Def_GroundTheory_PAdicHodge_NormalizedTraceClosure
import Definitions.hex_ee.hex_7f.Def_GroundTheory_PAdicHodge_CyclotomicTower
import Definitions.hex_1f.hex_9d.Def_GroundTheory_PAdicHodge_TateNormalizedTrace
import Theorems.hex_6a.hex_1f.Thm_GroundTheory_PAdicHodge_tateTrace_add_of_mem
import Theorems.hex_b4.hex_5d.Thm_GroundTheory_PAdicHodge_norm_tateTrace_le_of_mem
import Theorems.hex_5f.hex_a8.Thm_GroundTheory_PAdicHodge_extendToClosure_add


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
open IntermediateField Module Set
noncomputable section
variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] K]
variable {K}
namespace GroundTheory.PAdicHodge
theorem _root_.solution (n : ℕ) {x x' : ℂ_[p]} (hx : x ∈ cyclotomicCompletion K)
    (hx' : x' ∈ cyclotomicCompletion K) :
    tateTraceHat K n (x + x') = tateTraceHat K n x + tateTraceHat K n x' :=
  (extendToClosure_add (tateTrace_add_of_mem n) (norm_tateTrace_le_of_mem n) hx hx').2
end GroundTheory.PAdicHodge
