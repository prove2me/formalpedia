-- Prove2me | solution 1 for P2M_GroundTheory_Variant__N1_single_mem_initialCoordSubspace_e77891a93558
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:59.098678+00:00
-- url     : https://prove2.me/submissions/b15e6961-e147-4f22-a7cb-7d4a27d484ad

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Variant₂ GroundTheory.Variant₂.N1
namespace GroundTheory.Variant₂.N1
theorem _root_.solution {K : Type*} [Field K] {n k : ℕ} {j : Fin n} (hj : (j : ℕ) < k)
    (c : K) : Pi.single j c ∈ (initialCoordSubspace k : Submodule K (Fin n → K)) := by
  intro i hi
  have : i ≠ j := by
    intro h; subst h; omega
  simp [this]
end GroundTheory.Variant₂.N1
