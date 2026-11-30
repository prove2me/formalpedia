-- Prove2me | solution 1 for Formalism.L2.NTheta.lamAt_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:24:06.667605+00:00
-- url     : https://prove2.me/submissions/4c829604-23f9-441f-bed6-d10909707815

import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
namespace Formalism.L2.NTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
private theorem lamAt_eq_v_of_lt {R : Ranks} (h : HCParam R) {n : ℕ} (hn : n < R.k - 1) :
    lamAt h n = h.v ⟨n, hn⟩ := by
  unfold lamAt
  rw [dif_pos hn]
private theorem lamAt_eq_neg_b_of_not_lt {R : Ranks} (h : HCParam R) {n : ℕ} (hn : ¬ n < R.k - 1)
    (hm : n - (R.k - 1) < R.m) : lamAt h n = -h.b ⟨n - (R.k - 1), hm⟩ := by
  unfold lamAt
  rw [dif_neg hn, dif_pos hm]
end Formalism.L2.NTheta
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.NTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.NTheta
theorem _root_.solution {R : Ranks} (h : HCParam R) (n : ℕ) : ∃ z : ℤ, lamAt h n = z := by
  by_cases hn : n < R.k - 1
  · rw [lamAt_eq_v_of_lt h hn]
    exact h.v_int ⟨n, hn⟩
  · by_cases hm : n - (R.k - 1) < R.m
    · rw [lamAt_eq_neg_b_of_not_lt h hn hm]
      obtain ⟨z, hz⟩ := h.b_int ⟨n - (R.k - 1), hm⟩
      exact ⟨-z, by rw [hz, Int.cast_neg]⟩
    · refine ⟨0, ?_⟩
      unfold lamAt
      rw [dif_neg hn, dif_neg hm, Int.cast_zero]
end Formalism.L2.NTheta
