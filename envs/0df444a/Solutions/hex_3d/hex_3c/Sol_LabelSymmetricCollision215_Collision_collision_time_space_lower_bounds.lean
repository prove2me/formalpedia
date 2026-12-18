-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.collision_time_space_lower_bounds
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:47:19.620139+00:00
-- url     : https://prove2.me/submissions/0222577b-86ca-40a2-bbaf-97fb71e4117f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor
import Theorems.hex_fe.hex_00.Thm_LabelSymmetricCollision215_Collision_corollary_4_18

open LabelSymmetricCollision215.Collision

/-- An empty workspace gives success probability `0`. -/
lemma success_eq_zero_of_isEmpty {M N T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [NeZero N]
    (hW : IsEmpty W) (A : Alg M N T W) (out : Reg M N W → Output M N) : success A out = 0 := by
  have hR : IsEmpty (Reg M N W) := ⟨fun b => hW.false b.2⟩
  unfold success
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, zero_div]

/-- Magniez–Zur, Theorem 4.19, PDF 34 / printed 32. Explicit constants: proof PDF 35 / printed 33. -/
theorem solution {M N T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [NeZero N]
    (hM : 0 < M) (A : Alg M N T W) (S : ℝ) (hspace : UsesSpace M N W S)
    (hN : 9 ≤ N) (hsym : LabelSymmetric A) (out : Reg M N W → Output M N)
    (hsuccess : (2 : ℝ)/3 ≤ success A out) :
    (N : ℝ)/54 ≤ (T : ℝ)^3 ∧ (N : ℝ)*logTwo N/108 ≤ (T : ℝ)^2*S := by
  have hN9 : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 0 < logTwo N := by
    unfold logTwo
    exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  -- the workspace is nonempty
  have hW : Nonempty W := by
    by_contra hW
    rw [not_nonempty_iff] at hW
    rw [success_eq_zero_of_isEmpty hW A out] at hsuccess
    linarith
  -- the space budget covers the address register: `S ≥ log₂ N`
  have hS : logTwo N ≤ S := by
    have hcard : (N : ℝ) ≤ Fintype.card (Reg M N W) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      have hW1 : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast Fintype.card_pos
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      push_cast
      have h0 : (0 : ℝ) ≤ N := hNpos.le
      have h5 : (1 : ℝ) ≤ M * Fintype.card W := by nlinarith
      nlinarith
    have h2 : (N : ℝ) ≤ (2 : ℝ) ^ S := le_trans hcard hspace
    unfold logTwo
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    have h3 := Real.log_le_log hNpos h2
    rw [Real.log_rpow (by norm_num)] at h3
    linarith
  obtain ⟨h1, h2⟩ := corollary_4_18 hM A S hspace hN hS hsym out
  -- at least one query is needed
  have hT : 1 ≤ T := by
    by_contra hT
    have hT0 : (T : ℝ) = 0 := by
      have : T = 0 := by omega
      exact_mod_cast this
    rw [hT0] at h1
    simp only [mul_zero, zero_div, zero_mul, zero_add] at h1
    rw [Real.sq_sqrt (by positivity)] at h1
    have : (2 : ℝ) / N ≤ 2 / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN9
    linarith
  have h3 := le_trans hsuccess (h2 hT)
  have hc : 0 ≤ 36 * (T : ℝ) ^ 2 / N := by positivity
  constructor
  · have h4 : 36 * (T : ℝ) ^ 2 / N * min (T : ℝ) (2 * S / logTwo N) ≤ 36 * (T : ℝ) ^ 2 / N * T :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hc
    have h5 : (2 : ℝ) / 3 ≤ 36 * (T : ℝ) ^ 2 / N * T := le_trans h3 h4
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos] at h5
    nlinarith
  · have h4 : 36 * (T : ℝ) ^ 2 / N * min (T : ℝ) (2 * S / logTwo N) ≤
        36 * (T : ℝ) ^ 2 / N * (2 * S / logTwo N) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hc
    have h5 : (2 : ℝ) / 3 ≤ 36 * (T : ℝ) ^ 2 / N * (2 * S / logTwo N) := le_trans h3 h4
    have h6 : 36 * (T : ℝ) ^ 2 / N * (2 * S / logTwo N) = 72 * ((T : ℝ) ^ 2 * S) / (N * logTwo N) := by
      field_simp
      ring
    rw [h6, le_div_iff₀ (mul_pos hNpos hL)] at h5
    have h7 : (N : ℝ) * logTwo N / 108 = (2 / 3 * (N * logTwo N)) / 72 := by ring
    rw [h7, div_le_iff₀ (by norm_num)]
    linarith
