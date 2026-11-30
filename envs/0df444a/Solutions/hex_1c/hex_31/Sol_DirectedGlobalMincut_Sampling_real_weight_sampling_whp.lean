-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.real_weight_sampling_whp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:02:41.759247+00:00
-- url     : https://prove2.me/submissions/f65a4570-9143-4b5f-aef1-0c12fcf46d17

import Mathlib
import Theorems.hex_bc.hex_ac.Thm_DirectedGlobalMincut_Sampling_real_weight_sampling_amplified

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hL : L ≤ lam) (c : ℕ) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, w e < 4 / 3 * L →
        ∑ σ : Fin (c * Nat.clog 2 n) → Fin k, (∏ i, p (σ i)) *
          (if ∀ i, ¬ OneRespects G (U (σ i)) S then 1 else 0) ≤ 1 / (n : ℝ) ^ c := by
  obtain ⟨k, p, U, hp0, hp1, hU, hb⟩ :=
    real_weight_sampling_amplified G r w hw lam hlam hcut L hL0 hL
  refine ⟨k, p, U, hp0, hp1, hU, fun S hS hwS => ?_⟩
  refine (hb S hS _).trans ?_
  have hlow : 0 ≤ (∑ e ∈ G.enteringArcs S, w e) / L - 1 := by
    have := hcut S hS
    rw [sub_nonneg, le_div_iff₀ hL0]; linarith
  have hup : (∑ e ∈ G.enteringArcs S, w e) / L - 1 ≤ 1 / 2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hL0]; linarith
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact r.elim0)
  have hpow : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by norm_num) n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc ((∑ e ∈ G.enteringArcs S, w e) / L - 1) ^ (c * Nat.clog 2 n)
      ≤ (1 / 2 : ℝ) ^ (c * Nat.clog 2 n) := pow_le_pow_left₀ hlow hup _
    _ ≤ 1 / (n : ℝ) ^ c := by
      rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
      rw [mul_comm c, pow_mul]
      exact pow_le_pow_left₀ hn0.le hpow c
