-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.algebraMap_mem_wittOverInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:38:35.362578+00:00
-- url     : https://prove2.me/submissions/a02335da-3f21-4401-9b67-f5dd8b422aed

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_7a.hex_06.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_wittOverInt_iff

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
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (hι : ∀ a, ‖ι a‖ ≤ 1)
    (c : WittVector p (ResidueField (normInteger K))) :
    algebraMap _ (WittOver p ι) c ∈ wittOverInt p ι := by
  rw [mem_wittOverInt_iff]
  intro n
  rw [algebraMap_wittOver, WittVector.map_coeff]
  exact hι _
end GroundTheory.PAdicHodge.ExtRobba
