-- Prove2me | solution 1 for GroundTheory.PAdicHodge.comp_cohenMap_of_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:09:21.932455+00:00
-- url     : https://prove2.me/submissions/43e6fe5d-d575-4986-aa6a-4dde72e8acfe

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Theorems.hex_89.hex_7c.Thm_GroundTheory_PAdicHodge_ringHom_ext_of_residue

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
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : normInteger K →+* normInteger K) (a : ℕ)
    (hσ : ∀ x, residue (normInteger K) (σ x) = residue (normInteger K) x ^ p ^ a) :
    σ.comp (cohenMap K p) =
      (cohenMap K p).comp (WittVector.map (iterateFrobenius (ResidueField (normInteger K)) p a)) := by
  apply ringHom_ext_of_residue
  intro w
  simp [hσ, iterateFrobenius_def]
end GroundTheory.PAdicHodge
