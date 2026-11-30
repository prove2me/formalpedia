-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.tailM_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:13:52.622495+00:00
-- url     : https://prove2.me/submissions/df706537-79c1-4730-b790-89437a0b4cfb

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Theorems.hex_8b.hex_3f.Thm_GroundTheory_PAdicHodge_Laurent_exists_tail_le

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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {c : ℤ → K} {ρ₁ ρ₂ ε : ℝ} (h1 : ConvergesAt c ρ₁) (h2 : ConvergesAt c ρ₂)
    (hε : 0 < ε) : ∀ n : ℤ, (tailM c ρ₁ ρ₂ ε : ℤ) < |n| →
      ‖c n‖ * ρ₁ ^ n ≤ ε ∧ ‖c n‖ * ρ₂ ^ n ≤ ε := by
  have h := exists_tail_le h1 h2 hε
  unfold tailM
  rw [dif_pos h]
  exact h.choose_spec
end GroundTheory.PAdicHodge.Laurent
