-- Prove2me | solution 1 for OnlineListLabeling.fixedAmbientCharge
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T01:03:45.783942+00:00
-- url     : https://prove2.me/submissions/b0078f4d-01e3-4896-aa6d-4699aa13ac38

import Theorems.hex_08.hex_a4.Thm_OnlineListLabeling_fixedAmbientLevelSum

open OnlineListLabeling

private theorem mean_le_const {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (b : ℝ)
    (hf : ∀ t, f t ≤ b) : mean f ≤ b := by
  unfold mean
  apply (div_le_iff₀ (show 0 < (Fintype.card α : ℝ) by positivity)).mpr
  calc
    _ ≤ ∑ _ : α, b := Finset.sum_le_sum fun t _ => hf t
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem solution :
    ∃ B : ℝ, 0 < B ∧
      ∀ (M k : ℕ) (η b : ℝ), 32 ≤ k + 1 → 0 < η → η < 1 → 2 < η * (k + 1 : ℕ) →
        (1 + η) * (k + 1 : ℕ) ≤ M → 0 ≤ b →
        (∀ (p : Priority) (i : ℕ),
          (((zenoTree M (k + 1) η p).levelNodes i).map
            fun s => (s.slack (k + 1) η)⁻¹).sum / (2 : ℝ) ^ i ≤ b) →
        mean (fixedAmbientEditCost M k η) ≤ 1 + B * b * logThreeHalves (k + 1) := by
  obtain ⟨D, hD, hsum⟩ := fixedAmbientLevelSum
  refine ⟨3 * D, by positivity, ?_⟩
  intro M k η b hk hη hη₁ hslack hcap hb hlevels
  let K := k + 1
  let L := Nat.log2 K
  have hp : (2 : ℝ) ^ L ≤ (K : ℝ) := by
    exact_mod_cast (Nat.le_log2 (show K ≠ 0 by omega) |>.mp (show L ≤ K.log2 from le_rfl))
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hp
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hlog1 : 1 ≤ logCost K := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ K by exact_mod_cast (show 2 ≤ K by omega))
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  have hlen : ((L + 2 : ℕ) : ℝ) ≤ 3 * logCost K := by
    change (L : ℝ) ≤ logCost K at hlog
    push_cast
    linarith
  have haggregate :
      (∑ i ∈ Finset.range (L + 2), mean (fun t : PriorityTable M K =>
        (((zenoTree M K η t.priority).levelNodes i).map
          fun s => (s.slack K η)⁻¹).sum / (2 : ℝ) ^ i)) ≤ 3 * logCost K * b := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (L + 2), b := Finset.sum_le_sum fun i _ =>
        mean_le_const _ _ (fun t => hlevels t.priority i)
      _ = ((L + 2 : ℕ) : ℝ) * b := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hlen hb
  exact (hsum M k η hk hη hη₁ hslack hcap).trans (by
    have hscaled := mul_le_mul_of_nonneg_left haggregate (show 0 ≤ D * Real.sqrt (logCost K) by positivity)
    apply le_trans (add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hscaled)
    unfold logThreeHalves
    change 1 + D * Real.sqrt (logCost K) * (3 * logCost K * b) ≤
      1 + 3 * D * b * (logCost K * Real.sqrt (logCost K))
    ring_nf
    rfl)
