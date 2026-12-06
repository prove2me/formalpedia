-- Prove2me | solution 1 for ssc_d1_packing_padding
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:30.905982+00:00
-- url     : https://prove2.me/submissions/73d3ac2f-db13-4f8e-aafe-c166e6c5bf5e

import Theorems.hex_dc.hex_2d.Thm_ssc_d1_packing_load
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


theorem solution {l r e : ℕ} (ends : Fin e → Fin l × Fin r) (k Δ L : ℕ) (hk : 0 < k) (hL : 0 < L)
    (leftDegree : ∀ v, (Finset.univ.filter (fun i => (ends i).1 = v)).card ≤ Δ)
    (rightDegree : ∀ v, (Finset.univ.filter (fun i => (ends i).2 = v)).card ≤ Δ)
    (sparse : 2*(k*k)^2*Δ ≤ e) (room : (k*k)*L ≤ e) :
    let H := 2*e/((k*k)*L)+1
    (∀ γ : Fin k × Fin k, Ssc.D1.labelLoad ends (Ssc.D1.greedyColoring ends k hk) γ ≤ H*L) ∧
      (H*L)*(k*k) ≤ 3*e := by
  let D := k*k
  let W := D*L
  let H := 2*e/W+1
  have dp : 0 < D := Nat.mul_pos hk hk
  have wp : 0 < W := Nat.mul_pos dp hL
  have upper : H*W ≤ 3*e := by
    have le := Nat.div_mul_le_self (2*e) W
    change W ≤ e at room
    dsimp [H]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have lower : 2*e < H*W := by
    have rem := Nat.mod_lt (2*e) wp
    have div := Nat.div_add_mod (2*e) W
    dsimp [H]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2*e/W) W]
    omega
  have dr : 0 < (D:ℝ) := by exact_mod_cast dp
  have sq : (2:ℝ)*(D:ℝ)^2*Δ ≤ e := by exact_mod_cast sparse
  have root : Real.sqrt (2*(e:ℝ)*Δ) ≤ (e:ℝ)/D := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨div_nonneg (by positivity) dr.le,?_⟩
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos dr 2)).mpr
    nlinarith [mul_le_mul_of_nonneg_right sq (show 0 ≤ (e:ℝ) by positivity)]
  change (∀ γ, Ssc.D1.labelLoad ends (Ssc.D1.greedyColoring ends k hk) γ ≤ H*L) ∧ H*L*D ≤ 3*e
  have same : H*L*D = H*W := by dsimp [W]; ring
  refine ⟨fun γ => ?_,same ▸ upper⟩
  have load := ssc_d1_packing_load ends k Δ hk leftDegree rightDegree γ
  have castD : (D:ℝ) = (k:ℝ)*k := by simp [D]
  rw [← castD] at load
  have cap : (Ssc.D1.labelLoad ends (Ssc.D1.greedyColoring ends k hk) γ:ℝ) ≤ (2*(e:ℝ))/D := by
    calc
      _ ≤ (e:ℝ)/D + (e:ℝ)/D := load.trans (add_le_add le_rfl root)
      _ = _ := by ring
  have capN : Ssc.D1.labelLoad ends (Ssc.D1.greedyColoring ends k hk) γ * D ≤ 2*e := by
    exact_mod_cast (le_div_iff₀ dr).mp cap
  have combined := capN.trans (same.symm ▸ lower.le)
  exact Nat.le_of_mul_le_mul_right combined dp
