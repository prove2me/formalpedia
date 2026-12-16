-- Prove2me | solution 1 for GlobalTheory.TaylorInj.rel_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T02:13:33.708514+00:00
-- url     : https://prove2.me/submissions/ccf79b17-29d1-4152-8358-1c83f56c1bbf

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
import Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
import Theorems.hex_06.hex_b2.Thm_GlobalTheory_Ex_LabelsAllLevels_rel_pow
import Theorems.hex_49.hex_b3.Thm_GlobalTheory_LabelsAgree_rel_pow
import Theorems.hex_53.hex_68.Thm_GlobalTheory_LevelOfPairing_rel_pow
import Theorems.hex_e4.hex_ed.Thm_GlobalTheory_RelationPowers_rel_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TaylorInj
variable {σ S : Type} [CommRing S]
theorem solution {a : ℕ} {F G : MvPowerSeries σ S} (h : Rel a F G) (k : ℕ) :
    Rel (a * k) (F ^ k) (G ^ k) := by
  unfold GlobalTheory.TaylorInj.Rel at h ⊢
  obtain ⟨hG, hFG⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ihG, ihFG⟩ := ih
    have hFk : ((a * k : ℕ) : ℕ∞) ≤ (F ^ k).order := by
      have := MvPowerSeries.min_order_le_add (f := G ^ k) (g := F ^ k - G ^ k)
      rw [add_sub_cancel] at this
      refine le_trans (le_min ihG (le_trans ?_ ihFG)) this
      exact_mod_cast Nat.le_succ _
    refine ⟨?_, ?_⟩
    · rw [pow_succ]
      refine le_trans ?_ MvPowerSeries.le_order_mul
      calc ((a * (k + 1) : ℕ) : ℕ∞) = ((a * k : ℕ) : ℕ∞) + (a : ℕ∞) := by push_cast; ring
        _ ≤ _ := add_le_add ihG hG
    · have e : F ^ (k + 1) - G ^ (k + 1) = F ^ k * (F - G) + (F ^ k - G ^ k) * G := by ring
      rw [e]
      refine le_trans (le_min ?_ ?_) MvPowerSeries.min_order_le_add
      · refine le_trans ?_ MvPowerSeries.le_order_mul
        calc ((a * (k + 1) + 1 : ℕ) : ℕ∞) = ((a * k : ℕ) : ℕ∞) + ((a + 1 : ℕ) : ℕ∞) := by push_cast; ring
          _ ≤ _ := add_le_add hFk hFG
      · refine le_trans ?_ MvPowerSeries.le_order_mul
        calc ((a * (k + 1) + 1 : ℕ) : ℕ∞) = ((a * k + 1 : ℕ) : ℕ∞) + (a : ℕ∞) := by push_cast; ring
          _ ≤ _ := add_le_add ihFG hG
