-- Prove2me | solution 1 for UpperTheory.GalN.V.WinC.sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:31:13.624024+00:00
-- url     : https://prove2.me/submissions/7d9809fe-4d1a-4fc5-8fbb-6736a1b354ad

import Mathlib
import Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree
import Theorems.hex_2d.hex_3c.Thm_UpperTheory_GalN_V_WinC_exists_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
namespace UpperTheory.GalN.V
namespace WinC
theorem _root_.solution {c s : ℝ} {B : Multiset ℂ} (h : WinC c s B) (hc : 0 < c) {n : ℕ} (hn : B.card = n + 1) :
    ‖B.sum‖ ≤ n * (s * c) + c := by
  obtain ⟨b0, hb0, hle⟩ := h.exists_le hc (by
    rintro rfl
    simp at hn)
  obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hb0
  rw [Multiset.card_cons] at hn
  have hB' : B'.card = n := by omega
  have hsum : ‖B'.sum‖ ≤ n * (s * c) := by
    refine (norm_multiset_sum_le _).trans ?_
    have hs' := Multiset.sum_le_card_nsmul (B'.map fun x => ‖x‖) (s * c) (by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
      exact (h.1 b (Multiset.mem_cons_of_mem hb)).2.le)
    rw [Multiset.card_map, hB', nsmul_eq_mul] at hs'
    exact hs'
  rw [Multiset.sum_cons]
  calc ‖b0 + B'.sum‖ ≤ ‖b0‖ + ‖B'.sum‖ := norm_add_le _ _
    _ ≤ n * (s * c) + c := by linarith
end WinC
end UpperTheory.GalN.V
