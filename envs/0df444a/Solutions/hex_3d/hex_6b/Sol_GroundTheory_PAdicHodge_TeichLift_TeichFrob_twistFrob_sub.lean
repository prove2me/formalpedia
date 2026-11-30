-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.twistFrob_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:00:26.81705+00:00
-- url     : https://prove2.me/submissions/90fba2ad-8f04-4927-bcc6-6dd37125f601

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Theorems.hex_1a.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_add
import Theorems.hex_0b.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_neg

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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
variable {F}
variable {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution {τ : Set.Ioo (0 : ℝ) 1} (hτ : ((F.powRadius τ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ)
    (w w' : Fin n → T.RobbaExt τ) :
    F.twistFrob A N τ hτ (w - w') = F.twistFrob A N τ hτ w - F.twistFrob A N τ hτ w' := by
  rw [sub_eq_add_neg, twistFrob_add, twistFrob_neg, ← sub_eq_add_neg]
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
