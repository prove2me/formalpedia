-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.norm_gammaRed_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:03:05.26466+00:00
-- url     : https://prove2.me/submissions/41c4d966-4c59-4e52-9ab3-a6c0f88cf83e

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_7a.hex_06.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_wittOverInt_iff
import Theorems.hex_44.hex_5c.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaRed_eq_coeff
import Theorems.hex_3b.hex_bc.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_gammaInt_iff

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
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (hι : ∀ a, ‖ι a‖ ≤ 1) {x : Gamma p ι} (hx : x ∈ gammaInt p ι) :
    ‖gammaRed p ι x‖ ≤ 1 := by
  rw [gammaRed_eq_coeff p ι hϖ]
  exact (mem_wittOverInt_iff p ι).1 ((mem_gammaInt_iff p ι hϖ hι).1 hx _) 0
end GroundTheory.PAdicHodge.ExtRobba
