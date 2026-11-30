-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.sum_filter_aC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:32:50.480697+00:00
-- url     : https://prove2.me/submissions/aba97082-edaa-49e5-abd8-d2c9e878f7f2

import Mathlib
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
import Definitions.hex_d6.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
import Theorems.hex_45.hex_67.Thm_DiscreteGroups_sglob_DzType_Kon_aC_mod
import Theorems.hex_0f.hex_f8.Thm_DiscreteGroups_sglob_DzType_Kon_aC_frob
import Theorems.hex_05.hex_f8.Thm_DiscreteGroups_sglob_DzType_Kon_N_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {F : Type} [Field F] [Finite F]
namespace DiscreteGroups.sglob.DzType.Kon
theorem _root_.solution {n : ℕ} (hn : 0 < n) (θ : AlgebraicClosure F →* ℂ) (ψ : F → ℂ) (k : ℕ) :
    ∑ l ∈ Finset.range (Nat.card F ^ n - 1), star (aC n θ (hT n ψ) l) *
      (((Finset.range n).filter fun i => k * Nat.card F ^ i ≡ l [MOD Nat.card F ^ n - 1]).card : ℂ) =
      (n : ℂ) * star (aC n θ (hT n ψ) k) := by
  classical
  have hN := N_pos (F := F) hn
  simp_rw [Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ i ∈ Finset.range n, ∑ l ∈ Finset.range (Nat.card F ^ n - 1),
      star (aC n θ (hT n ψ) l) * (if k * Nat.card F ^ i ≡ l [MOD Nat.card F ^ n - 1] then (1 : ℂ) else 0) =
      star (aC n θ (hT n ψ) k) := by
    intro i _
    have e2 : ∀ l ∈ Finset.range (Nat.card F ^ n - 1),
        star (aC n θ (hT n ψ) l) * (if k * Nat.card F ^ i ≡ l [MOD Nat.card F ^ n - 1] then (1 : ℂ) else 0) =
        if (k * Nat.card F ^ i) % (Nat.card F ^ n - 1) = l then star (aC n θ (hT n ψ) l) else 0 := by
      intro l hl
      have hl' : l % (Nat.card F ^ n - 1) = l := Nat.mod_eq_of_lt (Finset.mem_range.1 hl)
      by_cases hc : (k * Nat.card F ^ i) % (Nat.card F ^ n - 1) = l
      · rw [if_pos hc, if_pos (show k * Nat.card F ^ i ≡ l [MOD Nat.card F ^ n - 1] by
          unfold Nat.ModEq; rw [hl', hc]), mul_one]
      · rw [if_neg hc, if_neg (show ¬ k * Nat.card F ^ i ≡ l [MOD Nat.card F ^ n - 1] by
          unfold Nat.ModEq; rw [hl']; exact hc), mul_zero]
    rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.mod_lt _ hN)),
      aC_mod, aC_frob hn]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
end DiscreteGroups.sglob.DzType.Kon
