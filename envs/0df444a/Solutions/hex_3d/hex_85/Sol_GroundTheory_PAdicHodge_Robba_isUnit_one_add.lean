-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.isUnit_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:16:56.442464+00:00
-- url     : https://prove2.me/submissions/ef978519-b01a-4b62-af02-405eb20bec8e

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Theorems.hex_e9.hex_0a.Thm_GroundTheory_PAdicHodge_Laurent_cmul_one_add_geomInv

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
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {U : Robba K} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hU : ∀ ρ, s ≤ ρ → ρ < 1 → ConvergesAt U.coeff ρ ∧ gaussNorm U.coeff ρ < 1) :
    IsUnit (1 + U) := by
  let W : Robba K := ⟨geomInv U.coeff, ⟨s, hs1, fun ρ h1 h2 h3 =>
    (hU ρ h1 h2).1.geomInv h3 (hU ρ h1 h2).2⟩⟩
  have h : (1 + U) * W = 1 :=
    Robba.ext (cmul_one_add_geomInv hs0 (hU s le_rfl hs1).1 (hU s le_rfl hs1).2)
  exact ⟨⟨_, W, h, by rw [mul_comm]; exact h⟩, rfl⟩
end GroundTheory.PAdicHodge.Robba
