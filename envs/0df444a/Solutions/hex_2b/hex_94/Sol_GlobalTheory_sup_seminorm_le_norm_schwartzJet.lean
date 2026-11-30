-- Prove2me | solution 1 for GlobalTheory.sup_seminorm_le_norm_schwartzJet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:34:14.266385+00:00
-- url     : https://prove2.me/submissions/0f87d5c0-dfe0-4d45-9175-17178efbafd5

import Mathlib
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommute
import Theorems.hex_33.hex_6b.Thm_GlobalTheory_schwartzJet_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory
theorem _root_.solution (K N : ℕ) (f : SchwartzMap V ℂ) :
    (Finset.Iic (K, N)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) f ≤ ‖schwartzJet K N f‖ := by
  refine Seminorm.finset_sup_apply_le (norm_nonneg _) fun m hm => ?_
  rw [Finset.mem_Iic] at hm
  refine SchwartzMap.seminorm_le_bound ℂ m.1 m.2 f (norm_nonneg _) fun x => ?_
  have hn : m.2 < N + 1 := Nat.lt_succ_of_le hm.2
  calc ‖x‖ ^ m.1 * ‖iteratedFDeriv ℝ m.2 f x‖ ≤ (1 + ‖x‖) ^ K * ‖iteratedFDeriv ℝ m.2 f x‖ := by
        gcongr
        calc ‖x‖ ^ m.1 ≤ (1 + ‖x‖) ^ m.1 := by gcongr; linarith
          _ ≤ (1 + ‖x‖) ^ K := pow_le_pow_right₀ (by linarith [norm_nonneg x]) hm.1
    _ = ‖schwartzJet K N f ⟨m.2, hn⟩ x‖ := by
        rw [schwartzJet_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ ‖schwartzJet K N f ⟨m.2, hn⟩‖ := BoundedContinuousFunction.norm_coe_le_norm _ x
    _ ≤ ‖schwartzJet K N f‖ := norm_le_pi_norm _ _
end GlobalTheory
