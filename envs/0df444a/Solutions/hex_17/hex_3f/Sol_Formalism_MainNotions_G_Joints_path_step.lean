-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.path_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:37:05.751376+00:00
-- url     : https://prove2.me/submissions/6f9e2e3e-8a6a-4d60-96e1-931a19567898

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_e4.hex_16.Thm_Formalism_MainNotions_G_Joints_colH_ne_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {N r : ℕ} {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath r N LL d) (i : Fin N) :
    ∃ i1 i2 : Fin (N + 1), HStrip (P.mu i1) (P.mu i2) (d i) ∧
      ∀ c, IsUsed P.mu c i ↔ ∃ a, P.mu i1 a < c ∧ c ≤ P.mu i2 a := by
  have hstep := P.step i
  by_cases hv : LL.vec i = true
  · rw [if_pos hv] at hstep
    exact ⟨_, _, hstep, fun c => colH_ne_iff hstep.1 c⟩
  · rw [if_neg hv] at hstep
    refine ⟨_, _, hstep, fun c => ?_⟩
    rw [← colH_ne_iff hstep.1 c]
    exact ne_comm
end Formalism.MainNotions.G.Joints
