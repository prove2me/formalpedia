-- Prove2me | solution 1 for GroundTheory.PAdicHodge.tateTraceHat_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T05:28:51.385516+00:00
-- url     : https://prove2.me/submissions/a004fe6f-c04c-4c63-9543-b6671e88b8e8

import Mathlib
import Definitions.hex_a3.hex_23.Def_GroundTheory_PAdicHodge_NormalizedTraceTower
import Definitions.hex_a6.hex_44.Def_GroundTheory_PAdicHodge_NormalizedTraceClosure
import Definitions.hex_ee.hex_7f.Def_GroundTheory_PAdicHodge_CyclotomicTower
import Definitions.hex_1f.hex_9d.Def_GroundTheory_PAdicHodge_TateNormalizedTrace
import Theorems.hex_d2.hex_2f.Thm_GroundTheory_PAdicHodge_tateTrace_gal
import Theorems.hex_6a.hex_1f.Thm_GroundTheory_PAdicHodge_tateTrace_add_of_mem
import Theorems.hex_b4.hex_5d.Thm_GroundTheory_PAdicHodge_norm_tateTrace_le_of_mem
import Theorems.hex_87.hex_ad.Thm_GroundTheory_PAdicHodge_gal_mem_cyclotomicLimit
import Theorems.hex_64.hex_5f.Thm_GroundTheory_PAdicHodge_extendToClosure_smul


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
theorem _root_.solution (n : ℕ) (σ : Gal(PadicAlgCl p/K)) {x : ℂ_[p]}
    (hx : x ∈ cyclotomicCompletion K) : tateTraceHat K n (σ • x) = σ • tateTraceHat K n x :=
  extendToClosure_smul (tateTrace_add_of_mem n) (norm_tateTrace_le_of_mem n) σ
    (fun _ hy => gal_mem_cyclotomicLimit σ hy) (fun y _ => tateTrace_gal K σ n y) hx
end GroundTheory.PAdicHodge
